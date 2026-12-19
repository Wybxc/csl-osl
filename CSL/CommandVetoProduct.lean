import CSL.CommandVetoMove
import CSL.CommandProviderGap
import CSL.CommandMatch
import CSL.CommandWorkspace

/-! The mark, not the allocator-dependent logger, takes the frame.
The residual group can carry any assertion. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {old : Value Loc}
  {c k : Cmd Loc} {P A B : HCtx Loc}

/-- The two writes are coupled with exactly the same group of logs.
No closure assumption on that group is involved. -/
theorem veto_mark (d : Loc) (A : HCtx Loc) :
    let z := Value.loc d
    let D := fun b => Atom (pt z (.bool b))
    Triple (Resource (pt z (.bool true)) A) [cmd| choose(skip, *z := #false)]
      (Sep (Plus (D true) (D false)) A) := by
  intro z D
  rw [resource_unique (pt_unique ..)]
  have set := assign emp z (.bool true) (.bool false) (e := val _) (fun _ _ => rfl)
  rw [hsep_emp,hsep_emp] at set
  exact independent ((skip_spec _).either set) (.either .skip (.store (.val _) (.val _)))
    tight_plus _

theorem veto_fixed (d : Loc)
    (flag : ∀ ⦃s⦄, P s → ∀ ⦃h⦄, s.has h → h.get d = some (.bool false)) :
    let z := Value.loc d
    Triple P [cmd| choose(skip, *z := #false)] P := by
  intro z
  apply (skip_spec P).congr
  intro s m h i
  have read := flag m i
  funext a o
  apply propext
  rw [either_eval]
  have write : [cmd| *z := #false] h a o ↔ o = some h := by
    simp [store,slot_val d read,val,Heap.put_same read,z]
  rw [write]
  exact or_self_iff.symm

/-- The unmodified denials contribute an extra group. It can
overlap, or even coincide with, denials from the approval group. -/
theorem veto_columns (d : Loc) (A B : HCtx Loc) :
    let z := Value.loc d
    let D := fun b => Atom (pt z (.bool b))
    let no := Resource (pt z (.bool false)) B
    Triple (Plus (Resource (pt z (.bool true)) A) no) [cmd| choose(skip, *z := #false)]
      (Plus (Sep (Plus (D true) (D false)) A) no) := by
  intro z D no
  apply (veto_mark d A).plus
  exact veto_fixed d (fun _ m _ i => decision_read m i)

/-- Install any veto service with the two local contracts.
Only the base service needs the two-decision audit proof. -/
theorem veto_product (d : Loc) (made : Program c) (risk : Program k)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r)))))
    (contract : let D := fun b => Upper (Atom (fun h =>
      releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool b)))
      ∀ b, Triple (D b) k (Plus (D b) (D false))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let input := Resource (pt z old) P
    let no := Resource (pt z (.bool false)) B
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    Triple input (auditedLog x y z c)
      (Plus (Resource (pt z (.bool true)) A) no) →
    Triple input (auditedLog x y z (c ;; k)) (Plus (Sep marks A) no) := by
  intro _ _ _ _ _ _ base
  apply (base.bind (veto_columns d A B)).congr
  exact fun _ m _ i => (postpone_veto d made risk check contract m i).symm

/-- The original three-state suite, without strengthening any
request to require per-input progress. -/
theorem review_layout (q r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (reviews x y k) (review x) (Upper (Atom (releasable x y))) := by
  intro x y
  apply (review_spec x y k).weaken
  intro s m
  apply upper_atom.mpr
  intro h i
  obtain ⟨b,j⟩ := (decision_cases m h).mp i
  exact decision_releasable x y k b j

theorem direct_columns (q r d : Loc) (k : Int) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let B := fun b => Resource (pt z (.bool b)) (retryOutcomes x)
    Triple (Resource (pt z old) (reviews x y k)) (auditedLog x y z (review x))
      (Plus (B true) (B false)) := by
  intro x y z B
  apply audited_outcomes d old (review_source.program (fun _ => q))
  apply (review_spec x y k).weaken
  intro s m
  obtain ⟨l,f,rfl,i,j⟩ := plus_iff.mp m
  exact plus_iff.mpr ⟨l,f,rfl,
    upper_atom.mpr (fun h n => ⟨.int k,(i h).mp n⟩),
    upper_atom.mpr (fun h n => by simpa [decision,hsep_emp,x] using (j h).mp n)⟩

theorem reviewed_columns (q r d : Loc) (k : Int) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let L := retryOutcomes x
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    Triple (Resource (pt z old) (reviews x y k)) (auditedLog x y z (review x ;; veto x y))
      (Plus (Sep marks L) (Resource (pt z (.bool false)) L)) := by
  intro x y z L marks
  exact veto_product d (review_source.program (fun _ => q))
    (veto_source.program (fun i => if i = 0 then q else r))
    (review_layout q r k) (veto_contract q r) (direct_columns q r d k old)

/-- A comparison service: wait on negative scores too, but allow a
veto on a positive one. It has exactly the same pooled standalone
contract. Do not replace it for a caller that requires a response
on a negative score taken in isolation. -/
theorem single_origin_source :
    Source (fun ι : Fin 2 → Loc => onlyDecision (.loc (ι 0)) true ;;
      veto (.loc (ι 0)) (.loc (ι 1))) :=
  .seq ((onlyDecision_source true).reindex (fun _ => (0 : Fin 2))) veto_source

theorem single_origin (x y : Value Loc) (k : Int) :
    Triple (reviews x y k) (onlyDecision x true ;; veto x y)
      (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) :=
  (only_decision x y k true).bind (veto_yes x y k)

theorem single_origin_product (q r d : Loc) (k : Int) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    Triple (Resource (pt z old) (reviews x y k))
      (auditedLog x y z (onlyDecision x true ;; veto x y)) (Sep marks (retryOutcomes x)) := by
  intro x y z marks
  have made := (onlyDecision_source true).program (fun _ => q)
  have check := only_decision x y k true
  have shape : Atom (decision x y k true) ⊢ᶜ Upper (Atom (releasable x y)) :=
    fun _ m => upper_atom.mpr fun h i => decision_releasable _ _ _ _ ((m h).mp i)
  have base := ((open_status d old _).bind (frame check made (statusSlot d))).bind
    (keep_outcomes d true shape (fun _ m => upper_atom.mpr fun h i => load_cell ((m h).mp i)))
  rw [seq_assoc] at base
  apply (base.bind (veto_mark d _)).congr
  intro _ m _ i
  exact (postpone_veto d made (veto_source.program (fun j => if j = 0 then q else r))
    (check.weaken shape) (veto_contract q r) m i).symm

end
end CSL.Cmd.Settlement
