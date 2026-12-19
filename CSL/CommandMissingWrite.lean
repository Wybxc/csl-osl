import CSL.CommandLogRange

/-! The original Boolean-only retry client omits the write marking
a non-attempt. Its log passes the earlier conditional success test
but cannot replace the three-state log under the sharper contract. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc}
  {h : Heap Loc} {k : Int} {v : Bool}

/-- Conditional success alone cannot certify the presence of the
write that distinguishes non-attempts from successful retries. -/
theorem missing_write_passes (qt : q ≠ t) (r : Loc) (k : Int) (v : Bool) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Upper (Atom (hsep (decision x y k v) (pt z .unit))))
      ((stamp x y ;; publish x z) ;; retryReceipt x y z) (retryEvidence x z) := by
  intro x y z
  rintro X ⟨s,obs,m⟩
  let code := (stamp x y ;; publish x z) ;; retryReceipt x y z
  let result := fun g => ∃ a h, X a (some h) ∧ code h a (some g)
  let T := Heap.cell t (.unit : Value Loc)
  have cell (b) : hsep (pt x (.bool b)) (pt z .unit) ((Heap.cell q (.bool b)).join T) :=
    ⟨_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩
  obtain ⟨h,i⟩ := s.live
  obtain ⟨a,j⟩ := origin obs i
  obtain ⟨b,o⟩ := a.ready ((Heap.cell q .unit).join T)
  have hit : result ((Heap.cell q (.bool true)).join T) := by
    refine ⟨a,h,j,(retry_receipt_eval qt (upper_atom.mp m i) a _).mpr ⟨b,o,b,o,?_⟩⟩
    simp [T]
  refine ⟨⟨result,_,hit⟩,sees_extend obs ?_ (fun _ => Iff.rfl),upper_atom.mpr ?_,?_⟩
  · intro a g l bad
    obtain ⟨_,_,_,_,f⟩ := (retry_receipt_eval qt (upper_atom.mp m (seen obs l)) a _).mp bad
    cases f
  · rintro g ⟨a,w,l,e⟩
    obtain ⟨_,_,_,_,f⟩ := (retry_receipt_eval qt (upper_atom.mp m (seen obs l)) a _).mp e
    cases Option.some.inj f
    exact .inr ⟨_,cell _⟩
  · intro u slice
    exact lower_upper_atom.mpr ⟨_,(slice _).mpr ⟨hit,true,cell _⟩,cell _⟩

/-- One initialized decision and the all-free policy expose the
missing write. No control over a second input or policy is needed. -/
theorem missing_write_fails (qr : q ≠ r) (rt : r ≠ t) (qt : q ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    ¬ Triple (Upper (Atom (hsep (decision x y k v) (pt z .unit))))
      ((stamp x y ;; publish x z) ;; retryReceipt x y z)
      (Resource (pt z .unit) (retryOutcomes x)) := by
  intro x y z test
  obtain ⟨s,run,u,p,cover,give⟩ := test.test .allFree h
    (upper_atom.mpr (by rintro _ rfl; exact m))
  let T := Heap.cell t (.unit : Value Loc)
  let base := (Heap.cell q .unit).join T
  have first : Allocator.allFree.offers base r :=
    (Heap.join_none ..).mpr ⟨Heap.get_other _ _ qr.symm,Heap.get_other _ _ rt⟩
  obtain ⟨a,avoid⟩ := InfiniteLoc.fresh [q,r,t]
  have distinct : a ≠ q ∧ a ≠ r ∧ a ≠ t := by simpa using avoid
  have other : Allocator.allFree.offers base a :=
    (Heap.join_none ..).mpr ⟨Heap.get_other _ _ distinct.1,Heap.get_other _ _ distinct.2.2⟩
  have bad : s.has ((Heap.cell q (.bool false)).join T) :=
    (run.mem _).mp ((retry_receipt_eval qt m .allFree _).mpr
      ⟨r,first,a,other,by simp [T,distinct.2.1]⟩)
  obtain ⟨l,f,_,eq,j,_⟩ := cover _ bad
  obtain ⟨prior,extra⟩ := retryOutcomes_iff.mp p
  have read : ∀ w, pt x w l → w = .bool false := by
    intro w m
    have yes := Heap.join_owned (f := f) (show l.get q = some w from load_one m)
    rw [← eq,Heap.join_owned (Heap.get_cell ..)] at yes
    exact (Option.some.inj yes).symm
  have failed : pt x (.bool false) l := by
    rcases upper_atom.mp prior.1 j with w|⟨b,w⟩
    · cases read _ w
    · exact read _ w ▸ w
  obtain ⟨g,i,no⟩ := lower_upper_atom.mp (extra (lower_upper_atom.mpr ⟨l,j,failed⟩))
  obtain ⟨z,_,_,member⟩ := give g i
  obtain ⟨_,_,_,_,e⟩ := (retry_receipt_eval qt m .allFree _).mp ((run.mem _).mpr member)
  have unit := Heap.join_owned (f := z) (show g.get q = some .unit from load_one no)
  rw [Option.some.inj e,Heap.join_owned (Heap.get_cell ..)] at unit
  cases unit


/-- A common nonempty input for the two source programs. -/
theorem write_matters (qr : q ≠ r) (rt : r ≠ t) (qt : q ≠ t) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let input := Upper (Atom (hsep (decision x y 0 false) (pt z .unit)))
    let all := Resource (pt z .unit) (retryOutcomes x)
    let issue := stamp x y ;; publish x z
    (∃ s, input s) ∧ Triple input (issue ;; logRetry x y z) all ∧
      Triple input (issue ;; retryReceipt x y z) (retryEvidence x z) ∧
      ¬ Triple input (issue ;; retryReceipt x y z) all := by
  intro x y z input all issue
  let h := (Heap.cell q (.bool false)).join (Heap.cell t .unit)
  have start : hsep (decision x y 0 false) (pt z .unit) h := by
    simp only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp]
    exact ⟨_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩
  refine ⟨⟨Group.one h,upper_atom.mpr (by rintro _ rfl; exact start)⟩,?_,
    missing_write_passes qt r 0 false,missing_write_fails qr rt qt start⟩
  apply (log_outcomes q r t).strengthen
  rw [resource_upper_atom]
  intro s p
  apply upper_atom.mpr
  intro g i
  obtain ⟨l,f,cut,eq,w,u⟩ := upper_atom.mp p i
  exact ⟨l,f,cut,eq,decision_releasable x y 0 false w,u⟩

end
end CSL.Cmd.Settlement
