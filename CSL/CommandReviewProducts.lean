import CSL.CommandReviewCommon

/-! Three levels of receipt guarantees. Ordinary review can fail
even to have one common receipt. The veto ensures a common receipt
but can leave additional unmatched receipts. Intake supplies full
independence for any conforming reviewer. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int} {c : Cmd Loc}

/-- Each starting occurrence generates all three requests. This is
a single composite proof for any library satisfying the given contract. -/
theorem intake_issued (qt : q ≠ t) (made : Program c)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Upper (Atom (hsep (request x y k) (pt z .unit))))
      ((intake x y ;; c) ;; (stamp x y ;; publish x z)) (issued x z) := by
  intro x y z
  have check := frame (((intake_spec x y k).bind all).strengthen
    (upper_unique (cell_unique _ _ (pt_unique _ _))))
    ((intake_program x y).seq made) (pt z .unit)
  rw [resource_upper_atom] at check
  apply (issued_iff qt check).mpr
  intro s p h i a _ _ v
  obtain ⟨_,obs,m⟩ := check.test a h (upper_atom.mpr (by
    rintro _ rfl; exact upper_atom.mp p i))
  obtain ⟨y,j,d⟩ := framed_present m v
  exact ⟨y,(obs.mem y).mpr j,d⟩

theorem plain_no_common (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    ¬ Triple (Resource (pt z .unit) (reviews x y k))
      (review x ;; (stamp x y ;; publish x z)) (Lower (issued x z)) := by
  intro x y z common
  have localTest := (local_common_iff review_source (fun _ => q) qr qt rt
    (fun _ => qt) (review_spec x y k)).mp common
  exact plain_unpaired qr k ((review_paired_iff qr (review_source.program (fun _ => q))
    (review_spec x y k)).mpr localTest)

theorem veto_common (qt : q ≠ t) (r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (reviews x y k))
      ((review x ;; veto x y) ;; (stamp x y ;; publish x z)) (Lower (issued x z)) := by
  intro x y z
  let ι := fun i : Fin 2 => if i = 0 then q else r
  exact positive_common qt (reviewed_source.program ι) (reviewed_spec x y k)
    ((review_positive x y k).bind (veto_yes x y k))

/-- A real framed request gives a real three-state group. -/
theorem review_group (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (k : Int) (old : Value Loc := .unit) :
    ∃ s, Resource (pt (.loc t) old) (reviews (.loc q) (.loc r) k) s := by
  let x := Value.loc q
  let y := Value.loc r
  let z := Value.loc t
  have check := frame ((intake_spec x y k).strengthen
    (upper_unique (cell_unique _ _ (pt_unique _ _)))) (intake_program x y) (pt z old)
  rw [resource_upper_atom,hsep_comm] at check
  let h := ((Heap.cell r (.int k)).put q (some .unit)).put t (some old)
  have i : hsep (pt z old) (request x y k) h := by
    refine cell_intro ?_ (cell_intro (Heap.get_other _ _ qr) (by simp [y]))
    simp [Heap.cell,Heap.get_other _ _ qt.symm,Heap.get_other _ _ rt.symm]
  obtain ⟨s,_,m⟩ := check.test .allFree h (upper_atom.mpr (by rintro _ rfl; exact i))
  exact ⟨s,m⟩


theorem review_decline (x : Value Loc) :
    Triple (Atom (pt x (.int 0))) (review x) (Atom (pt x (.bool false))) := by
  have done := assign emp x (.int 0) (.bool false) (e := [operand| (0 < *x)])
    (fun h m => by simp [less,val,load_cell m])
  rw [hsep_emp,hsep_emp] at done
  unfold review
  refine Triple.bind (loop_done ?_ Cmd.skip) done
  intro s m
  exact upper_atom.mpr (fun h i => by simp [equal,load_one ((m h).mp i),val])

theorem veto_decline (x y : Value Loc) :
    Triple (Atom (pt x (.int 0))) (review x ;; veto x y) (Atom (pt x (.bool false))) := by
  apply (review_decline x).bind
  apply branch_no _ (skip_spec _)
  intro s m
  exact upper_atom.mpr (fun h i => load_one ((m h).mp i))

/-- The rejection has no ledger. It returns even under a policy
that never offers the ledger address. Producing an approval from
that same occurrence would require acquiring that address. -/
theorem veto_not_full (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    ¬ Triple (Resource (pt z .unit) (reviews x y k))
      ((review x ;; veto x y) ;; (stamp x y ;; publish x z)) (issued x z) := by
  intro x y z full
  let ι := fun i : Fin 2 => if i = 0 then q else r
  have made : Program (review x ;; veto x y) := reviewed_source.program ι
  have both := (issued_iff qt (frame (reviewed_spec x y k) made (pt z .unit))).mp full
  obtain ⟨s,p⟩ := review_group qr qt rt k
  have neg : ∃ h, s.has h ∧ hsep (pt x (.int 0)) (pt z .unit) h := by
    obtain ⟨_,m,_,give⟩ := p
    obtain ⟨_,_,rfl,_,u⟩ := plus_iff.mp m
    obtain ⟨_,l,rfl,_,no⟩ := plus_iff.mp u
    obtain ⟨h,i⟩ := l.live
    obtain ⟨f,d,w,j⟩ := give h (.inr (.inr i))
    exact ⟨_,j,h,f,d,rfl,(no h).mp i,w⟩
  obtain ⟨h,i,declined⟩ := neg
  obtain ⟨a,avoid⟩ := avoid_ports (fun _ : Fin 1 => r)
  have check := frame ((veto_decline x y).strengthen (upper_unique (pt_unique _ _)))
    made (pt z .unit)
  rw [resource_upper_atom] at check
  obtain ⟨out,obs,_⟩ := check.test a h (upper_atom.mpr (by rintro _ rfl; exact declined))
  obtain ⟨g,j⟩ := out.live
  obtain ⟨l,ans,_,_,_,e,d,_⟩ := both s p h i a g ((obs.mem g).mpr j) true
  have missing : h.get r = none := by
    obtain ⟨w,f,_,rfl,b,c⟩ := declined
    rw [show x = .loc q from rfl,pt_loc] at b
    rw [show z = .loc t from rfl,pt_loc] at c
    exact (Heap.join_none ..).mpr ⟨b.symm ▸ (Heap.get_other _ _ qr.symm),
      c.symm ▸ (Heap.get_other _ _ rt)⟩
  have empty := made.unoffered (avoid 0) missing ans
  simp only [decision,↓reduceIte] at d
  rw [hsep_comm] at d
  have held : l.get r = some (.int k) := e.symm ▸ Heap.join_owned (load_cell d)
  cases empty.symm.trans held


/-- Both client entry points use one shared address interface. -/
theorem issue_client_source {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      lib (ι ∘ wire) ;; (stamp x y ;; publish x (.loc (ι 2)))) ∧
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      (intake x y ;; lib (ι ∘ wire)) ;; (stamp x y ;; publish x (.loc (ι 2)))) := by
  have start : Source (fun ι : Fin 3 → Loc => intake (.loc (ι 0)) (.loc (ι 1))) := by
    unfold intake
    cmd_source
  exact ⟨.seq (src.reindex wire) issue_source,.seq (.seq start (src.reindex wire)) issue_source⟩

end
end CSL.Cmd.Settlement
