import CSL.CommandReviewCases

/-! Publish the bit in a caller slot and leave the handle pointing
to an allocated blank receipt. The two pieces can now be described
by genuine heap separation, with no projection of addresses. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t b : Loc}
  {k : Int} {v : Bool} {h g : Heap Loc}

/-- The receipt remains accessible for a later use or disposal. -/
def publish (x t : Value Loc) : Cmd Loc :=
  [cmd| *t := **x ;; **x := #()]

theorem publish_source :
    Source (fun ι : Fin 2 → Loc => publish (.loc (ι 0)) (.loc (ι 1))) := by
  unfold publish
  cmd_source

theorem issue_source :
    Source (fun ι : Fin 3 → Loc =>
      stamp (.loc (ι 0)) (.loc (ι 1)) ;; publish (.loc (ι 0)) (.loc (ι 2))) := by
  unfold stamp publish
  cmd_source

/-- Concrete representation used only to prove the decomposition. -/
def blank (q b : Loc) := (Heap.cell b (.unit : Value Loc)).put q (some (.loc b))

theorem publish_step {old : Value Loc} (qt : q ≠ t) (bq : b ≠ q) (bt : b ≠ t)
    (v : Bool) (a : Allocator Loc) (z) :
    let x := (Heap.cell b (.bool v)).put q (some (.loc b))
    publish (.loc q) (.loc t) (x.join (Heap.cell t old)) a z ↔
      z = some ((blank q b).join (Heap.cell t (.bool v))) := by
  intro x
  have clear : x.get t = none := by
    simp [x,Heap.cell,Heap.get_other _ _ qt.symm,Heap.get_other _ _ bt.symm]
  have ptr (w) : (x.join (Heap.cell t w)).get q = some (.loc b) :=
    Heap.join_owned (Heap.get_put ..)
  have content (w) : (x.join (Heap.cell t w)).get b = some (.bool v) :=
    Heap.join_owned ((Heap.get_other _ _ bq).trans (Heap.get_cell ..))
  have room : (x.join (Heap.cell t old)).get t = some old := by
    change (x.get t).or _ = _
    rw [clear]; exact Heap.get_cell ..
  have first o : [cmd| *#(Value.loc t) := **#(Value.loc q)] (x.join (Heap.cell t old)) a o ↔
      o = some (x.join (Heap.cell t (.bool v))) := by
    have read : [operand| **#(Value.loc q)] (x.join (Heap.cell t old)) = some (.bool v) := by
      simp [load,val,ptr,content]
    have dis : x.disj (Heap.cell t old) := ((Heap.emp_disj _).put clear _).symm
    have dis' : x.disj (Heap.cell t (.bool v)) := ((Heap.emp_disj _).put clear _).symm
    simp only [store,read,slot_val t room,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [Heap.join_comm dis,Heap.put_join clear,Heap.join_comm dis']
    simp [Heap.cell]
  have moved : x.put b (some .unit) = blank q b := by
    ext p
    by_cases eq : p = b
    · subst p; rw [Heap.get_put,blank,Heap.get_other _ _ bq,Heap.get_cell]
    rw [Heap.get_other _ _ eq]
    by_cases same : p = q
    · subst p; simp [x,blank]
    simp [x,blank,Heap.cell,Heap.get_other _ _ same,Heap.get_other _ _ eq]
  have other : (Heap.cell t (.bool v)).get b = none := Heap.get_other _ _ bt
  rw [publish,seq_single _ first]
  simp [store,slot,load,val,ptr,content,Heap.put_join other,moved]

/-- One formula covers both branches, including all and only the
actual offers. The caller's slot is present at allocation. -/
theorem issue_step {old : Value Loc} (qt : q ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) old) h)
    (a : Allocator Loc) (z) :
    (stamp (.loc q) (.loc r) ;; publish (.loc q) (.loc t)) h a z ↔
      ∃ b, a.offers ((Heap.cell q .unit).join (Heap.cell t old)) b ∧
        z = some ((blank q b).join (Heap.cell t (.bool v))) := by
  obtain ⟨g,f,d,rfl,ok,fr⟩ := m
  rw [pt_loc] at fr
  subst f
  have legal : Program (stamp (.loc q) (.loc r)) :=
    stamp_source.program (fun i => if i = 0 then q else r)
  have safe : ¬ stamp (.loc q) (.loc r) g (a.down (Heap.cell t old)) none := by
    rw [stamp_step ok]; simp
  have sim := legal.simulates a _ _ d safe
  have offer := Allocator.down_offers a (cell_disjoint qt .unit old)
  have valid b (o : a.offers ((Heap.cell q .unit).join (Heap.cell t old)) b) :
      b ≠ q ∧ b ≠ t := by
    obtain ⟨l,u⟩ := (Heap.join_none ..).mp (a.clear o)
    exact ⟨by rintro rfl; simp at l,by rintro rfl; simp at u⟩
  rw [seq,extend_apply,Outcome.bind_mem]
  simp only [sim.2,stamp_step ok,offer,reduceCtorEq,and_false,exists_false,false_or,
    Option.some.injEq]
  constructor
  · rintro ⟨_,⟨_,⟨b,o,rfl⟩,rfl⟩,run⟩
    exact ⟨b,o,(publish_step (old := old) qt (valid b o).1 (valid b o).2 v a z).mp run⟩
  · rintro ⟨b,o,e⟩
    exact ⟨_,⟨_,⟨b,o,rfl⟩,rfl⟩,(publish_step (old := old) qt (valid b o).1 (valid b o).2 v a z).mpr e⟩

end
end CSL.Cmd.Settlement
