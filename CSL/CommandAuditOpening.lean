import CSL.CommandDecisionTest

/-! The audit writes to the workspace, and eventually consumes it.
It still cannot consult the initial allocation entry again. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {c : Cmd Loc}
  {P R : HCtx Loc}

/-- The first allocation and all the later ones have different
domains, even when the old root already points to the chosen slot.
The reviewer is local and the log explicitly restores its workspace
before making each query. -/
theorem audit_open_iff (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let W := fun f => ∃ t, hsep (pt z (.loc t)) (pt (.loc t) .unit) f
    Triple (Resource (pt z old) P) (auditedLog x y z c) R ↔
      Triple (Resource W P) (c ;; keepDecision x y z) R := by
  intro x y z W
  apply allocate_then_iff made check
  intro s m g i t ne f cut a b same
  let D := Heap.cell d (.loc t)
  let T := Heap.cell t (.unit : Value Loc)
  let base := Heap.cell q (.unit : Value Loc)
  have layout := upper_atom.mp m i
  have flag : ∃ v, g.get q = some (.bool v) := by
    rcases layout with no|⟨_,yes⟩
    · exact ⟨false,load_one no⟩
    · exact ⟨true,load_cell yes⟩
  obtain ⟨v,read⟩ := flag
  have beside : base.disj f := ((beside_cell ..).mpr ((cut q).resolve_left (by simp [read]))).symm
  have sep : T.disj D := cell_disjoint ne.symm _ _
  have extend : (base.join T).disj D :=
    ((Heap.disj_join ..).mpr ⟨((Heap.disj_join ..).mp beside).2.symm,sep.symm⟩).symm
  have agree : (a.down D).offers (base.join T) = (b.down D).offers (base.join T) := by
    rw [Allocator.down_offers _ extend,Allocator.down_offers _ extend,Heap.join_assoc]
    have pol := congrArg (fun u : Allocator Loc => u.offers base) same
    rw [Allocator.down_offers _ beside,Allocator.down_offers _ beside] at pol
    exact pol.symm
  have shape : hsep (hsep (releasable x y) (pt (.loc t) .unit)) (pt z (.loc t)) (g.join f) := by
    rw [hsep_assoc]
    exact ⟨_,_,cut,rfl,layout,T,D,sep,rfl,by simp [T],by simp [D,z]⟩
  have log := log_same_offers q r d t _ shape _ shape a b agree
  have bit : load (val x) (g.join f) = some (.bool v) := Heap.join_owned read
  unfold keepDecision
  rw [branch,bit]
  cases v <;> exact seq_policy log (by intros; rfl)

end
end CSL.Cmd.Settlement
