import CSL.Acceptance
import CSL.ForwardCases
import CSL.Counter

/-! A one-use storage identity can escape in a receipt without reaching
the ledger. The observed service is interchangeable with a pure Boolean
choice even under a fixed policy. -/
namespace CSL
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

theorem Triple.bool_iff_coin {c : Comp Loc} (hc : Prog c) (i : Value Loc) :
    Triple (AtRow (i,Heap.emp)) c (Atom fun v h => (∃ b, v = .bool b) ∧ emp h) ↔
      ∀ h, c (i,h) = fromInput Counter.coin (i,h) := by
  have coin (h : Heap Loc) (a : Allocator Loc) (z) :
      fromInput Counter.coin (i,h) a z ↔ ∃ v, (∃ b, v = .bool b) ∧ z = some (v,h) := by
    rw [Counter.coin_eval]
    constructor
    · rintro (e|e)
      · exact ⟨_,⟨true,rfl⟩,e⟩
      · exact ⟨_,⟨false,rfl⟩,e⟩
    · rintro ⟨_,⟨b,rfl⟩,e⟩
      cases b
      · exact .inr e
      · exact .inl e
  constructor
  · intro t h
    funext a z; apply propext
    exact (hc.answers_frame t.at_answers h a z).trans (coin h a z).symm
  · intro t
    apply Triple.of_answers ⟨_,true,rfl⟩
    intro a z; rw [t]; exact coin _ _ _

namespace Receipt

/-- The first field is a released address. Only equality on this
identity is allowed. The decision is independent ordinary choice. -/
def tokens (_ : Var) : Expr Loc :=
  choices fun b : Bool => [heap| let: p := ref #() in Free p ;; (p,{bool b})]

theorem tokens_eval (x : Row Loc) (a : Allocator Loc) (z) :
    fromInput tokens x a z ↔
      ∃ b p, a.offers x.2 p ∧ z = some (.pair (.loc p) (.bool b),x.2) := by
  apply exists_congr; intro b
  change (Raw.letIn (Raw.ref (Raw.val .unit)) fun v =>
    Raw.letIn (Raw.release (Raw.val v)) fun _ =>
      Raw.binary Value.pair (Raw.val v) (Raw.val (.bool b))).run x a z ↔ _
  simp only [Raw.binary_val,Raw.let_run,Raw.ref_val,Raw.free_val]
  exact alloc_free_eval .unit (fun p => .pair p (.bool b)) x a z

theorem tokens_depend : ¬ Blind (fromInput (tokens (Loc := Loc))) := by
  obtain ⟨p,_⟩ := Heap.fresh (Heap.emp (Loc := Loc))
  obtain ⟨q,clear⟩ := (Heap.cell p Value.unit).fresh
  intro blind
  let a := prefer (fun _ => p)
  let x : Row Loc := (.unit,Heap.emp)
  let y : Row Loc := (.pair (.loc q) (.bool true),Heap.emp)
  have out : fromInput tokens x .allFree (some y) :=
    (tokens_eval ..).mpr ⟨true,q,rfl,rfl⟩
  rw [blind x .allFree a] at out
  obtain ⟨b,r,m,e⟩ := (tokens_eval ..).mp out
  have eq : r = p := (prefer_free rfl r).mp m
  subst r
  have same : q = p := Value.loc.inj (Value.pair.inj (congrArg Prod.fst (Option.some.inj e))).1
  subst q; simp at clear

theorem tokens_not_numbered : ¬ Service (fromInput (tokens (Loc := Loc))) := by
  intro service
  obtain ⟨r,h,reply⟩ := (service.offer 0).test .allFree _ (fun _ => Iff.rfl)
  obtain ⟨p,_⟩ := Heap.fresh (Heap.emp (Loc := Loc))
  have m := (h.mem (.pair (.loc p) (.bool true),Heap.emp)).mp
    ((tokens_eval ..).mpr ⟨true,p,rfl,rfl⟩)
  obtain ⟨_,⟨n,e⟩,_⟩ := upper_atom.mp ((replies_iff _ _).mp reply).1 m
  cases (Value.pair.inj e).1

theorem tokens_project : fromInput (decision tokens) = fromInput (Counter.coin (Loc := Loc)) := by
  rw [decision_code]
  funext x a z; apply propext
  have get (p : Loc) (b : Bool) : fromInput (fun t => [heap| Snd t])
      (.pair (.loc p) (.bool b),x.2) a z ↔ z = some (.bool b,x.2) := by
    change (Raw.project false (Raw.val (.pair (.loc p) (.bool b)))).run _ _ _ ↔ _
    rw [Raw.project_pair]; rfl
  rw [seq,extend_apply,Outcome.bind_mem,Counter.coin_eval]
  constructor
  · rintro (⟨_,bad⟩|⟨y,u,t⟩)
    · obtain ⟨_,_,_,e⟩ := (tokens_eval ..).mp bad; contradiction
    obtain ⟨b,p,_,e⟩ := (tokens_eval ..).mp u
    cases Option.some.inj e
    cases b
    · exact .inr ((get ..).mp t)
    · exact .inl ((get ..).mp t)
  · obtain ⟨p,m⟩ := a.ready x.2
    rintro (e|e)
    · exact .inr ⟨_,(tokens_eval ..).mpr ⟨true,p,m,rfl⟩,(get ..).mpr e⟩
    · exact .inr ⟨_,(tokens_eval ..).mpr ⟨false,p,m,rfl⟩,(get ..).mpr e⟩

/-- Invalid projection is observable even with a successful branch. -/
theorem malformed_receipt (x : Row Loc) (a : Allocator Loc) :
    let c := fromInput (decision (fun _ => choose [heap| (#0,#true)] [heap| #false]))
    c x a none ∧ c x a (some (.bool true,x.2)) := by
  dsimp only
  rw [decision_code]
  constructor
  · apply seq_fault.mpr
    refine .inr ⟨(.bool false,x.2),⟨false,rfl⟩,?_⟩
    change (Raw.project false (Raw.val (.bool false))).run _ _ _
    rw [Raw.project,Raw.let_val]; rfl
  · apply seq_normal.mpr
    refine ⟨(.pair (.int 0) (.bool true),x.2),⟨true,?_⟩,?_⟩
    · change (Raw.binary Value.pair (Raw.val (.int 0)) (Raw.val (.bool true))).run _ _ _
      rw [Raw.binary_val]; rfl
    · change (Raw.project false (Raw.val (.pair (.int 0) (.bool true)))).run _ _ _
      rw [Raw.project_pair]; rfl

/-- A library that rejects just one public request number. -/
def except (n : Nat) (x : Var) : Expr Loc :=
  [heap| if: x = #n then {fault} else {invoke tokens (var x)}]

private theorem except_apply (n m : Nat) (h : Heap Loc) :
    fromInput (except n) (request m,h) =
      if m = n then Raw.fault.run (request m,h) else fromInput tokens (request m,h) := by
  let u : Raw.Expr Loc := Raw.call (fromInput tokens) (fromInput_prog tokens) (Raw.val (request m))
  change (Raw.ifThenElse (Raw.equal (Raw.val (request m)) (Raw.val (request n)))
    Raw.fault u).run (request m,h) = _
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  by_cases e : m = n
  · simp [request,e]
  · have ne : (m : Int) ≠ (n : Int) := by omega
    simp [request,e,ne,u,Raw.call_val]

theorem except_iff (n m : Nat) :
    Triple (AtRow (request (Loc := Loc) m,Heap.emp)) (fromInput (decision (except n)))
      (Atom fun v g => (∃ b, v = .bool b) ∧ emp g) ↔ m ≠ n := by
  rw [Triple.bool_iff_coin (fromInput_prog _) _]
  constructor
  · rintro test rfl
    have bad : fromInput (decision (except m)) (request m,Heap.emp) (.allFree (Loc := Loc)) none := by
      rw [decision_code,seq_fault,except_apply,ite_eq_left rfl]
      exact .inl rfl
    rw [test,Counter.coin_eval] at bad; simp at bad
  · intro ne h
    rw [← tokens_project,decision_code,decision_code]
    simp only [seq,except_apply,ite_eq_right ne]

end Receipt

namespace Relay
open Gate Receipt Queue

/-- Two loops and a receipt with a dangling first component implement
the full contract, for arbitrary admissible routes and payloads. -/
theorem tokens_forward {p j : Loc} (ne : p ≠ j) [Nonempty I] (a : Routes Loc I) :
    Triple (inputs a p j)
      (forward pollFlag (fun x => invoke redeem (tickets x)) tokens p j) (result a j) := by
  have gate : Filter p (atFlag pollFlag p) := by rw [pollFlag_code]; exact spin_ok p
  refine forward_from_logs ne gate tickets_ok a (fun i => log_decisions j _ _ ?_)
  exact (Triple.bool_iff_coin (fromInput_prog _) _).mpr (fun _ => congrFun tokens_project _)

/-- Exact reuse criterion between deployments. Gates, addresses,
payloads, old ledgers and even the indexing sets may all change.
A test can only guarantee the activated keys that it exercised. -/
theorem redeploy_iff {I J : Type} [Nonempty I] [Nonempty J]
    {p j u l : Loc} {f g : Var → Expr Loc} {P : Ctx Loc}
    (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (a : Routes Loc I) (admissible : P ⊢ᶜ inputs a p j) (sat : ∃ r, P r)
    (ne' : u ≠ l) (gate' : Filter u (atFlag g u))
    (d : Routes Loc J) (sat' : ∃ r, inputs d u l r) :
    (∀ q s, Triple P (forward f q s p j) (entries a p) →
      Triple (inputs d u l) (forward g q s u l) (result d l)) ↔
      ∀ k : Active d, ∃ i : Active a, a.dest i.val = d.dest k.val := by
  have real : ∃ r, inputs a p j r := by
    obtain ⟨r,m⟩ := sat; exact ⟨r,admissible m⟩
  have first (q s) := acceptance_iff (q := q) (s := s) ne gate a admissible sat
    (visible_entries ne a real) (fun _ h => h)
  have last (q s) := acceptance_iff (q := q) (s := s) ne' gate' d (fun _ h => h) sat'
    (fun _ h => h) (visible_entries ne' d sat')
  constructor
  · intro all k
    apply Classical.byContradiction; intro missing
    let n := d.dest k.val
    have ok : Triple (UnitAtom emp) (fromInput (fun _ => unit))
        (Upper (Atom (Loc := Loc) fun _ => emp)) := by
      rw [unit_emp]; exact (Triple.const _ .unit).eachOut rfl
    have passes := (first (fun _ => unit) (except n)).mpr ⟨ok,
      fun i => (except_iff n _).mpr (fun eq => missing ⟨i,eq⟩)⟩
    have later := (last _ _).mp (all _ _ passes)
    exact ((except_iff n _).mp (later.2 k)) rfl
  · intro matchKey q s test
    obtain ⟨wait,offer⟩ := (first q s).mp test
    apply (last q s).mpr
    refine ⟨wait,?_⟩
    intro k
    obtain ⟨i,e⟩ := matchKey k
    rw [← e]
    exact offer i

end Relay
end
end CSL
