import CSL.CommandReceiptRepair

/-! A Boolean accepting a non-attempt can hide the reason a check
passed. Store unit on that branch so a conditional assertion can
refer to the group that actually retried. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t b : Loc} {v : Bool}
  {h : Heap Loc} {k : Int} {old : Value Loc}

/-- The extra write marks exactly the branch on which no retry
took place. The ordinary cleanup is shared by both branches. -/
def logRetry (x y z : Value Loc) : Cmd Loc :=
  [cmd| if: *x == y then {retryReceipt x y z} else ({retryReceipt x y z} ;; *x := #())]

theorem logRetry_source :
    Source (fun ι : Fin 3 → Loc =>
      logRetry (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2))) :=
  .branch (.equal (.load (.port 0)) (.port 1)) retryReceipt_source
    (.seq retryReceipt_source (.store (.port 0) (.lit .unit)))

theorem log_retry_eval (qt : q ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) old) h)
    (a : Allocator Loc) (z) :
    let x := Value.loc q
    let y := Value.loc r
    let u := Value.loc t
    ((stamp x y ;; publish x u) ;; logRetry x y u) h a z ↔
      ∃ b, a.offers ((Heap.cell q .unit).join (Heap.cell t old)) b ∧
      ∃ d, a.offers ((Heap.cell q .unit).join (Heap.cell t .unit)) d ∧
        z = some ((Heap.cell q (if b = r then .bool (decide (d = r)) else .unit)).join
          (Heap.cell t .unit)) := by
  intro x y u
  rw [after_publication qt m]
  apply exists_congr
  intro j
  apply and_congr_right
  intro o
  obtain ⟨l,f⟩ := (Heap.join_none ..).mp (a.clear o)
  have go := retry_after_publish qt (b := j) (by rintro rfl; simp at l)
    (by rintro rfl; simp at f) v r a
  let g := (blank q j).join (Heap.cell t (.bool v))
  let T := Heap.cell t (.unit : Value Loc)
  have ptr : [operand| *x] g = some (.loc j) := Heap.join_owned (Heap.get_put ..)
  have bit : [operand| *x == y] g = some (.bool (decide (j = r))) := by simp [equal,ptr,val,y]
  rw [logRetry,branch,bit]
  by_cases e : j = r
  · subst j
    rw [decide_eq_true rfl]
    simpa using go z
  rw [decide_eq_false e]
  obtain ⟨d,u'⟩ := a.ready ((Heap.cell q .unit).join T)
  have once (z) : retryReceipt x y u g a z ↔ z = some ((Heap.cell q (.bool true)).join T) := by
    unfold g x y u
    have eq := go z
    dsimp only at eq
    rw [eq]
    simp only [e,false_implies,decide_true]
    exact ⟨by rintro ⟨_,_,t⟩; exact t,fun k => ⟨d,u',k⟩⟩
  change (retryReceipt x y u ;; store (val x) (val .unit)) g a z ↔ _
  have old : ((Heap.cell q (.bool true)).join T).get q = some (.bool true) :=
    Heap.join_owned (Heap.get_cell ..)
  have free : T.get q = none := Heap.get_other _ _ qt
  rw [seq_single _ once,store,show slot (val x) _ = some q from slot_val q old]
  simp only [val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Heap.put_join free,
    show (Heap.cell q (.bool true)).put q (some .unit) = Heap.cell q .unit by simp [Heap.cell],
    ite_eq_right e]
  exact ⟨fun p => ⟨d,u',p⟩,by rintro ⟨_,_,i⟩; exact i⟩


/-- Non-attempt, failed retry and successful retry are all possible
at one actual input and policy. The contract cannot demand only
successful executions. -/
theorem log_three (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) h) (z) :
    let x := Value.loc q
    let y := Value.loc r
    let u := Value.loc t
    ((stamp x y ;; publish x u) ;; logRetry x y u) h .allFree z ↔
      ∃ w, (w = .unit ∨ ∃ l, w = .bool l) ∧
        z = some ((Heap.cell q w).join (Heap.cell t .unit)) := by
  intro x y u
  refine (log_retry_eval qt m .allFree z).trans ?_
  let base := (Heap.cell q .unit).join (Heap.cell t .unit)
  have first : Allocator.allFree.offers base r :=
    (Heap.join_none ..).mpr ⟨Heap.get_other _ _ qr.symm,Heap.get_other _ _ rt⟩
  obtain ⟨d,avoid⟩ := InfiniteLoc.fresh [q,r,t]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at avoid
  have other : Allocator.allFree.offers base d :=
    (Heap.join_none ..).mpr ⟨Heap.get_other _ _ avoid.1,Heap.get_other _ _ avoid.2.2⟩
  constructor
  · rintro ⟨b,_,j,_,rfl⟩
    refine ⟨_,?_,rfl⟩
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  · rintro ⟨_,rfl|⟨(_|_),rfl⟩,rfl⟩
    · exact ⟨d,other,r,first,by simp [avoid.2.1]⟩
    · exact ⟨r,first,d,other,by simp [avoid.2.1]⟩
    · exact ⟨r,first,r,first,by simp⟩

end
end CSL.Cmd.Settlement
