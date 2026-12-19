import CSL.RefreshContract
import CSL.FrameSources
import CSL.Requery

/-! A cached observation or a fresh pointer-reuse experiment. The
individual cache entries are sensitive, even though a cache with both
possible old contents has the full product guarantee. -/
namespace CSL.Cache
noncomputable section
open HeapLang Requery
variable {Loc : Type} [InfiniteLoc Loc]

theorem stalled (p : Loc) (R : HCtx Loc) :
    (¬ Triple (UnitAtom emp) (fromInput (Loc := Loc) (fun _ => diverge)) (fun _ => True)) ∧
    Triple (Sep (UnitAtom (stored (.loc p))) R) (client (fun _ => diverge) (.loc p))
      (Sep (Atom (consistent (.loc p))) R) := by
  constructor
  · rw [unit_emp]
    intro t
    obtain ⟨_,bad⟩ := t.progress .allFree (x := (.unit,Heap.emp)) (fun _ => Iff.rfl)
    exact bad.elim
  · exact isolated ((supplier_iff (fun _ => diverge)).mpr (fun _ bad => bad.elim)) p R

/-- A cache hit never hides a failing refresh. -/
theorem fault_fails (p : Loc) (b : Bool) :
    ¬ Triple (UnitAtom (pt (.loc p) (.bool b))) (client (fun _ => fault) (.loc p))
      (Upper (Atom (consistent (.loc p)))) := by
  rw [← one_bit_iff,supplier_iff]
  intro t
  obtain ⟨_,bad⟩ := t none rfl
  contradiction

/-- The reply is Boolean on every path. Leaving a fresh cell behind
still violates the client contract. -/
theorem leak_fails (p : Loc) (b : Bool) :
    ¬ Triple (UnitAtom (pt (.loc p) (.bool b)))
      (client (fun _ => [heap| ref #true ;; #false]) (.loc p))
      (Upper (Atom (consistent (.loc p)))) := by
  rw [← one_bit_iff,supplier_iff]
  intro t
  have a : fromInput (fun _ => [heap| ref #true ;; #false]) (.unit,Heap.emp) .allFree
      (some (.bool false,Heap.cell p (.bool true))) := by
    change ((Raw.ref (Raw.val (.bool true))).run ;; constVal (.bool false)) _ _ _
    rw [Raw.ref_val]
    exact seq_normal.mpr ⟨_,⟨p,rfl,rfl⟩,rfl⟩
  obtain ⟨_,bad⟩ := t _ a
  have e := congrArg (fun y : Row Loc => y.2.get p) (Option.some.inj bad)
  simp at e

theorem probe_offer :
    Triple (UnitAtom emp)
      (either (fromInput (fun _ => probe)) (constVal (.bool false)))
      (Upper (Atom (Loc := Loc) fun v h => (∃ b, v = .bool b) ∧ emp h)) := by
  apply (supplier_iff _).mpr
  intro z run
  change probe.run (.unit,Heap.emp) Allocator.allFree z at run
  obtain ⟨b,_,e⟩ := (probe_eval ..).mp run
  exact ⟨b,e⟩

theorem probe_product (p : Loc) (R : HCtx Loc) :
    Triple (Sep (UnitAtom (stored (.loc p))) R) (client (fun _ => probe) (.loc p))
      (Sep (Atom (consistent (.loc p))) R) :=
  isolated probe_offer p R

theorem probe_result (p : Loc) (b d : Bool) (a : Allocator Loc) :
    client (fun _ => probe) (.loc p) (.unit,Heap.cell p (.bool b)) a
      (some (.bool d,Heap.cell p (.bool d))) ↔
      d = b ∨ reuse a (Heap.cell p (.bool b)) d := by
  rw [client_code,either_eval,read_hit (Heap.get_cell ..),seq_normal]
  refine or_congr ?_ ?_
  · simp only [Option.some.injEq,Prod.mk.injEq,Value.bool.injEq]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  · have run (z) : fromInput (fun _ => probe) (.unit,Heap.cell p (.bool b)) a z ↔
        ∃ i, reuse a (Heap.cell p (.bool b)) i ∧ z = some (.bool i,Heap.cell p (.bool b)) :=
      probe_eval (.unit,Heap.cell p (.bool b)) a z
    constructor
    · rintro ⟨x,h,g⟩
      obtain ⟨i,u,e⟩ := (run _).mp h
      cases Option.some.inj e
      have res := (install_at _ (Heap.get_cell ..) _ _).mp g
      have eq : d = i := Value.bool.inj (congrArg Prod.fst (Option.some.inj res))
      exact eq.symm ▸ u
    · intro h
      exact ⟨_,(run _).mpr ⟨d,h,rfl⟩,(install_at _ (Heap.get_cell ..) _ _).mpr (by simp [Heap.cell])⟩

/-- Each old bit, taken alone, is sensitive to the policy. -/
theorem probe_sensitive (p : Loc) (b : Bool) :
    ∃ a a' : Allocator Loc, client (fun _ => probe) (.loc p) (.unit,Heap.cell p (.bool b)) a ≠
      client (fun _ => probe) (.loc p) (.unit,Heap.cell p (.bool b)) a' := by
  obtain ⟨a,h⟩ := realize (Heap.cell p (.bool b)) b
  refine ⟨Allocator.allFree,a,?_⟩
  intro e
  have yes := (probe_result p b (!b) .allFree).mpr (.inr (reuse_all _ _))
  rw [e,probe_result,h] at yes
  cases b <;> simp at yes

/-- The same program is safe for each subset, but its product
guarantee is lost when the exact input Atom is replaced by Upper. -/
theorem probe_subset (p : Loc) :
    Triple (Upper (UnitAtom (stored (.loc p)))) (client (fun _ => probe) (.loc p))
        (Upper (Atom (consistent (.loc p)))) ∧
    ¬ ∀ R, Triple (Sep (Upper (UnitAtom (stored (.loc p)))) R)
        (client (fun _ => probe) (.loc p)) (Sep (Upper (Atom (consistent (.loc p)))) R) := by
  have t := safe probe_offer p
  refine ⟨t,fun all => ?_⟩
  obtain ⟨a,b,e⟩ := probe_sensitive p true
  exact e ((t.independent_iff_rows (withParam_prog _ _)).mp all _
    ⟨rfl,true,p,rfl,rfl⟩ a b)

end
end CSL.Cache
