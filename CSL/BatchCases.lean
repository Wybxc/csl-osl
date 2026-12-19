import CSL.Batch
import CSL.BindCases
import CSL.Counter
import CSL.Deterministic

/-! Limits of public cuts and exact tests with a partial service. -/
namespace CSL
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

/-- Blindness of the first program alone does not guarantee a public
cut. A Boolean choice emits both rows at each actual strategy. Testing
the continuation on the same two rows can separate the strategies. -/
theorem choice_no_cut :
    let f := fromInput (Loc := Loc) Counter.coin
    let q := Lower (AtRow (Requery.flagRow true))
    Blind f ∧ Triple (UnitAtom emp) (f ;; Requery.compareAgain) q ∧
      ¬ HasCut (UnitAtom emp) f Requery.compareAgain q := by
  intro f q
  rw [unit_emp]
  have coin (a : Allocator Loc) (z) : f (.unit,Heap.emp) a z ↔
      ∃ b, z = some (Requery.flagRow b) := by
    rw [show f = fromInput Counter.coin from rfl,Counter.coin_eval]
    constructor
    · rintro (e|e)
      · exact ⟨true,e⟩
      · exact ⟨false,e⟩
    · rintro ⟨b,e⟩; cases b
      · exact .inr e
      · exact .inl e
  have same : Blind f := fun x a b => funext fun z =>
    propext ((Counter.coin_eval x a z).trans (Counter.coin_eval x b z).symm)
  refine ⟨same,lower_point_iff.mpr ?_,?_⟩
  · intro a
    constructor
    · intro bad
      rcases seq_fault.mp bad with u|⟨y,m,h⟩
      · obtain ⟨_,e⟩ := (coin a _).mp u; contradiction
      obtain ⟨_,_,e⟩ := (Requery.compare_eval ..).mp h
      contradiction
    · obtain ⟨_,⟨b,rfl⟩,u⟩ := (fixed_exit (Requery.uniform_exact a)
        (Requery.flagRow true)).mp ⟨true,rfl⟩
      exact seq_normal.mpr ⟨_,(coin _ _).mpr ⟨b,rfl⟩,u⟩
  · rintro ⟨M,t,k⟩
    obtain ⟨s,seen,h⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    have eq : s = Requery.bothFlags := by
      apply Group.ext; intro y
      rw [← seen.mem,coin]
      exact exists_congr fun _ => (Option.some.injEq ..).to_iff
    subst s
    have failed := (sat_iff Requery.mismatched_exact q).mp
      (k.run Requery.same_visible_input h)
    have eq : Requery.flagRow (Loc := Loc) true = Requery.flagRow false :=
      lower_atRow.mp failed
    simp [Requery.flagRow] at eq

namespace HeapLang

/-- A key without a reply is still checked. Changing its silence to
a fault is observable even though all required replies remain. -/
theorem silent_key (fail : Bool) :
    let k := fun x => [heap| if: x = #0 then #0 else {if fail then fault else diverge}]
    Triple (Atom (Loc := Loc) fun v h => (v = .int 0 ∨ v = .int 1) ∧ emp h)
      (fromInput fun x => [heap| (x,{k x})]) (AtRow (.pair (.int 0) (.int 0),Heap.emp)) ↔
      fail = false := by
  intro k
  obtain ⟨p,_⟩ := Heap.fresh (Heap.emp (Loc := Loc))
  let A := fun i : Value Loc => i = .int 0 ∨ i = .int 1
  let D := fun i v : Value Loc => i = .int 0 ∧ v = .int 0
  let P : Ctx Loc := Atom (fun i h => A i ∧ emp h)
  have pre : P ⊢ᶜ Resource emp P := by rw [resource_emp]; exact fun _ m => m
  have sat : ∃ r, P r :=
    ⟨⟨row (fun i h => A i ∧ emp h),(.int 0,Heap.emp),.inl rfl,rfl⟩,fun _ => Iff.rfl⟩
  have law := batch_iff k (A := A) (D := D) (p := p)
    (by rintro _ (rfl|rfl) _ <;> rfl) (by rintro _ _ _ ⟨_,rfl⟩ _; rfl)
    ⟨.int 0,.int 0,.inl rfl,rfl,rfl⟩ (by rintro h e; change h = Heap.emp at e; subst h; rfl)
    pre sat
  rw [resource_emp] at law
  have eq : Atom (fun z g => (∃ i v, A i ∧ D i v ∧ z = .pair i v) ∧ emp g) =
      AtRow (.pair (.int 0) (.int 0),Heap.emp) := by
    funext r; apply propext
    apply forall_congr'; intro y; apply iff_congr Iff.rfl
    constructor
    · rintro ⟨⟨_,_,_,⟨rfl,rfl⟩,e⟩,g⟩
      exact Prod.ext e g
    · intro h
      change y = (.pair (.int 0) (.int 0),Heap.emp) at h; subst y
      exact ⟨⟨_,_,.inl rfl,⟨rfl,rfl⟩,rfl⟩,rfl⟩
  rw [eq] at law
  apply law.trans
  have run : fromInput k = BindCases.checkZero (Loc := Loc) fail := rfl
  rw [run]
  constructor
  · intro h
    have e := h (.int 1) (.inr rfl) .allFree none
    cases fail
    · rfl
    · simp [BindCases.checkZero_eval] at e
  · rintro rfl _ (rfl|rfl) a z <;> simp [BindCases.checkZero_eval,D]

end HeapLang
end
end CSL
