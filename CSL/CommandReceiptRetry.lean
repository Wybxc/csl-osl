import CSL.CommandReviewReuse
import CSL.CommandClients

/-! A caller tests for reuse of its released ledger address. Finish
with every temporary cell released and one Boolean in the review slot.
The reset clears t to unit before the possible second allocation. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t b : Loc} {v : Bool}

/-- Release the blank receipt and recheck just when it reused the
ledger address. Both probes use the same reader policy. -/
def retryReceipt (x y z : Value Loc) : Cmd Loc :=
  [cmd| *z := #() ;; free(*x) ;; {recheck x y (probe x)}]

theorem retryReceipt_source :
    Source (fun ι : Fin 3 → Loc =>
      retryReceipt (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2))) :=
  .seq (.store (.port 2) (.lit .unit))
    (.seq (.free (.load (.port 0))) (recheck_source 0 1 (probe_source 0)))

theorem retry_client_source {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      (lib (ι ∘ wire) ;; (stamp x y ;; publish x z)) ;; retryReceipt x y z) :=
  .seq (issue_client_source src wire).1 retryReceipt_source

private theorem clear_receipt (bq : b ≠ q) (bt : b ≠ t)
    (a : Allocator Loc) (z) :
    let x := Value.loc q
    [cmd| free(*x)] ((blank q b).join (Heap.cell t .unit)) a z ↔
      z = some ((Heap.cell q (.loc b)).join (Heap.cell t .unit)) := by
  intro x
  have ptr : [operand| *x] ((blank q b).join (Heap.cell t .unit)) = some (.loc b) :=
    Heap.join_owned (Heap.get_put ..)
  have owns : ((blank q b).join (Heap.cell t .unit)).get b = some .unit :=
    Heap.join_owned ((Heap.get_other _ _ bq).trans (Heap.get_cell ..))
  have gone : (blank q b).put b none = Heap.cell q (.loc b) := by
    ext p
    by_cases same : p = b
    · subst p
      simp [Heap.cell,Heap.get_other _ _ bq]
    rw [Heap.get_other _ _ same]
    by_cases hit : p = q
    · subst p; simp [blank]
    simp [blank,Heap.cell,Heap.get_other _ _ hit,Heap.get_other _ _ same]
  have fresh : (Heap.cell t (.unit : Value Loc)).get b = none := Heap.get_other _ _ bt
  simp [free,slot,ptr,owns,Heap.put_join fresh,gone]

private theorem retry_step (qt : q ≠ t) (r b : Loc) (a : Allocator Loc) (z) :
    let x := Value.loc q
    let T := Heap.cell t (.unit : Value Loc)
    recheck x (.loc r) (probe x) ((Heap.cell q (.loc b)).join T) a z ↔
      ∃ d, a.offers ((Heap.cell q .unit).join T) d ∧
        z = some ((Heap.cell q (.bool (decide (b = r → d = r)))).join T) := by
  intro x T
  have free : T.get q = none := Heap.get_other _ _ qt
  have owned (u) : ((Heap.cell q u).join T).get q = some u :=
    Heap.join_owned (Heap.get_cell ..)
  have read (u) : [operand| *x] ((Heap.cell q u).join T) = some u := owned u
  have write (u w) z : store (val x) (val w) ((Heap.cell q u).join T) a z ↔
      z = some ((Heap.cell q w).join T) := by
    simp [store,val,x,slot_val q (owned u),Heap.put_join free]
    simp [Heap.cell]
  have test : [operand| *x == #(Value.loc r)] ((Heap.cell q (.loc b)).join T) =
      some (.bool (decide (b = r))) := by simp [equal,read,val]
  rw [recheck,branch,test]
  by_cases e : b = r
  · subst b
    rw [decide_eq_true rfl]
    change (store (val x) (val .unit) ;; (probe x ;;
      store (val x) (equal (load (val x)) (val (.loc r))))) _ a z ↔ _
    rw [seq_single _ (write _ .unit),seq,extend_apply,Outcome.bind_mem]
    have clear (d) : ((Heap.cell q .unit).join T).put q (some (.loc d)) =
        (Heap.cell q (.loc d)).join T := by rw [Heap.put_join free]; simp [Heap.cell]
    have compare (d) :
        store (val x) (equal (load (val x)) (val (.loc r)))
          ((Heap.cell q (.loc d)).join T) a z ↔
        z = some ((Heap.cell q (.bool (decide (d = r)))).join T) := by
      rw [store,equal,read]
      simp [val,x,slot_val q (owned _),Heap.put_join free]
      simp [Heap.cell]
    simp only [show x = .loc q from rfl,probe_eval (owned .unit),clear,reduceCtorEq,
      and_false,exists_false,false_or,Option.some.injEq]
    simp only [show Value.loc q = x from rfl, true_implies]
    constructor
    · rintro ⟨_,⟨d,o,rfl⟩,run⟩
      exact ⟨d,o,(compare d).mp run⟩
    · rintro ⟨d,o,eq⟩
      exact ⟨_,⟨d,o,rfl⟩,(compare d).mpr eq⟩
  · rw [decide_eq_false e]
    change store (val x) (val (.bool true)) _ a z ↔ _
    rw [write]
    obtain ⟨d,u⟩ := a.ready ((Heap.cell q .unit).join T)
    simp only [e,false_implies,decide_true]
    exact ⟨fun m => ⟨d,u,m⟩,by rintro ⟨_,_,m⟩; exact m⟩


theorem retry_after_publish (qt : q ≠ t) (bq : b ≠ q) (bt : b ≠ t)
    (v : Bool) (r : Loc) (a : Allocator Loc) (z) :
    let T := Heap.cell t (.unit : Value Loc)
    retryReceipt (.loc q) (.loc r) (.loc t)
        ((blank q b).join (Heap.cell t (.bool v))) a z ↔
      ∃ d, a.offers ((Heap.cell q .unit).join T) d ∧
        z = some ((Heap.cell q (.bool (decide (b = r → d = r)))).join T) := by
  intro T
  have clear : (blank q b).get t = none := by
    simp [blank,Heap.cell,Heap.get_other _ _ qt.symm,Heap.get_other _ _ bt.symm]
  have put (z) : store (val (.loc t)) (val .unit)
      ((blank q b).join (Heap.cell t (.bool v))) a z ↔ z = some ((blank q b).join T) := by
    rw [write_old_slot (.val _) (v := .unit) rfl clear,add_cell clear .unit]
  rw [retryReceipt,seq_single _ put,seq_single _ (clear_receipt bq bt a)]
  exact retry_step qt r b a z

theorem after_publication {old : Value Loc} {h : Heap Loc} {k : Int}
    (qt : q ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) old) h)
    (tail : Cmd Loc) (a : Allocator Loc) (z) :
    ((stamp (.loc q) (.loc r) ;; publish (.loc q) (.loc t)) ;; tail) h a z ↔
      ∃ b, a.offers ((Heap.cell q .unit).join (Heap.cell t old)) b ∧
        tail ((blank q b).join (Heap.cell t (.bool v))) a z := by
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,bad⟩|⟨g,step,run⟩)
    · obtain ⟨_,_,e⟩ := (issue_step qt m a _).mp bad
      contradiction
    obtain ⟨b,o,e⟩ := (issue_step qt m a _).mp step
    cases Option.some.inj e
    exact ⟨b,o,run⟩
  · rintro ⟨b,o,w⟩
    exact .inr ⟨_,(issue_step qt m a _).mpr ⟨b,o,rfl⟩,w⟩

/-- When b differs from r there is no second allocation. Quantifying
a dummy offer d in that branch gives true for every d, and the policy
is nonempty. When b is r the second offer is an actual retry. -/
theorem retry_receipt_eval {old : Value Loc} {h : Heap Loc} {k : Int}
    (qt : q ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) old) h)
    (a : Allocator Loc) (z) :
    let x := Value.loc q
    let y := Value.loc r
    let u := Value.loc t
    ((stamp x y ;; publish x u) ;; retryReceipt x y u) h a z ↔
      ∃ b, a.offers ((Heap.cell q .unit).join (Heap.cell t old)) b ∧
      ∃ d, a.offers ((Heap.cell q .unit).join (Heap.cell t .unit)) d ∧
        z = some ((Heap.cell q (.bool (decide (b = r → d = r)))).join (Heap.cell t .unit)) := by
  intro x y u
  rw [after_publication qt m]
  apply exists_congr
  intro b
  apply and_congr_right
  intro o
  obtain ⟨l,f⟩ := (Heap.join_none ..).mp (a.clear o)
  exact retry_after_publish qt (by rintro rfl; simp at l) (by rintro rfl; simp at f) v r a z

end
end CSL.Cmd.Settlement
