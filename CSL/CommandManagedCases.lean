import CSL.CommandManagedTest
import CSL.CommandLogPrivate

/-! Concrete uses and limits of the size-only acceptance test. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc}

/-- A standalone contract for a two-port reviewer can be checked
using just the total remaining size in the complete claim client.
There is no common spare target even for this fixed group. -/
theorem claim_size_iff (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    {lib : (Fin 2 → Loc) → Cmd Loc} (src : Source lib) (old : Value Loc) :
    let c := lib (fun i => if i = 0 then q else r)
    let P := Atom (claims q d)
    Triple (Resource (pt (.loc d) old) P) (managedLog (.loc q) (.loc r) (.loc d) c)
      (Upper (Atom twoCells)) ↔
      Triple P c (Upper (Atom (releasable (.loc q) (.loc r)))) :=
  (managed_iff (F := pt (.loc d) old) qr src _ (claim_room qd rd)
    ⟨old,by simp⟩ (fun _ m => ⟨old,m⟩)).2

/-- Even the real allocating client can mask the use of a dangling
root name. The library has a single port q and never dereferences d. -/
theorem dangling_managed (qd : q ≠ d) (qr : q ≠ r) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let P := Upper (Atom (pt x z))
    (∃ s, Resource (pt z old) P s) ∧
      Triple (Resource (pt z old) P) (managedLog x y z (reuseTest x)) (retryEvidence x z) ∧
      ¬ Triple P (reuseTest x) (Upper (Atom (releasable x y))) := by
  intro x y z P
  obtain ⟨_,success,fail⟩ := dangling_log qd qr
  refine ⟨?_,(open_status d old P).bind (success.bind (return_status x d)),fail⟩
  refine ⟨Group.one ((Heap.cell q z).join (Heap.cell d old)),?_⟩
  unfold P
  rw [resource_upper_atom]
  apply upper_atom.mpr
  rintro _ rfl
  exact ⟨_,_,cell_disjoint qd _ _,rfl,by simp [x],by simp [z]⟩

/-- Reject a ticket but forget to release its ledger. All logging
obligations still hold beside that extra resource, so safety and
group progress alone cannot certify the expected footprint. -/
theorem forgotten_ledger (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let P := Resource (pt z old) (Resource (pt y .unit) (Upper (Atom (pt x y))))
    let client := managedLog x y z [cmd| *x := #false]
    Triple P client (Resource (pt y .unit) (retryEvidence x z)) ∧
      ¬ Triple P client (Upper (Atom twoCells)) := by
  intro x y z P client
  have set := assign_upper x y (.bool false) emp (d := val x) (e := val (.bool false))
    (fun _ _ => ⟨rfl,rfl⟩)
  rw [hsep_emp,hsep_emp] at set
  have localCheck : Triple (Upper (Atom (pt x y))) [cmd| *x := #false]
      (Upper (Atom (releasable x y))) :=
    set.weaken (fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i))
  have legal : Source (fun ι : Fin 1 → Loc => [cmd| *#(Value.loc (ι 0)) := #false]) :=
    .store (.port 0) (.lit (.bool false))
  have made : Program client := (managedLog_source legal (fun _ => 0)).program
    (fun i => if i = 0 then q else if i = 1 then r else d)
  have extra : Triple P client (Resource (pt y .unit) (retryEvidence x z)) := by
    unfold P
    rw [resource_comp,hsep_comm,← resource_comp]
    exact frame (managed_log d old (.store (.val _) (.val _)) localCheck) made _
  refine ⟨extra,fun size => ?_⟩
  let h := (Heap.cell q y).join (Heap.cell r .unit)
  have cut : h.disj (Heap.cell d old) := by
    rw [beside_cell]
    simp [h,Heap.cell,Heap.get_other _ _ qd.symm,Heap.get_other _ _ rd.symm]
  have input : P (Group.one (h.join (Heap.cell d old))) := by
    unfold P
    rw [resource_upper_atom,resource_upper_atom]
    apply upper_atom.mpr
    rintro _ rfl
    exact ⟨_,_,cut,rfl,⟨_,_,cell_disjoint qr _ _,rfl,by simp [x],by simp [y]⟩,by simp [z]⟩
  obtain ⟨s,_,⟨u,record,cover,_⟩,bound⟩ := (extra.both size).test .allFree _ input
  obtain ⟨g,i⟩ := s.live
  obtain ⟨l,f,sep,rfl,j,cell⟩ := cover _ i
  have gone := twoCells.no_surplus sep (upper_atom.mp (evidence_two _ _ record) j)
    (upper_atom.mp bound i)
  have read : f.get r = some .unit := load_one cell
  simp [gone] at read

end
end CSL.Cmd.Settlement
