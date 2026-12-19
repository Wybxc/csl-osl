import CSL.CommandSelector
import CSL.CommandDecisionLog

/-! Two statically linked providers share one routing and result
cell. The selected provider may overwrite the cell immediately.
The final pair consists of two literals. Erasure uses only equality
on entire values and preserves the original policy. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {d : Loc} {b m : Bool}
  {s : Group (Heap Loc)} {h : Heap Loc} {P Q : HCtx Loc} {c : Cmd Loc}

private def recordProvider (z : Value Loc) (mode : Bool) : Cmd Loc :=
  [cmd| if: *z then *z := #(Value.pair (.bool mode) (.bool true))
               else *z := #(Value.pair (.bool mode) (.bool false))]

def reportBy (z : Value Loc) (client : Bool → Cmd Loc) : Cmd Loc :=
  [cmd| if: *z then ({client true} ;; {recordProvider z true})
               else ({client false} ;; {recordProvider z false})]

def dropProvider (z : Value Loc) : Cmd Loc :=
  [cmd| *z := if: *z == #(Value.pair (.bool true) (.bool true))
        then #true else (*z == #(Value.pair (.bool false) (.bool true)))]

theorem reportBy_source (i : Fin n) {lib : Bool → (Fin n → Loc) → Cmd Loc}
    (src : ∀ m, Source (lib m)) :
    Source (fun ι => reportBy (.loc (ι i)) (fun m => lib m ι)) := by
  have label (m) : Source (fun ι : Fin n → Loc => recordProvider (.loc (ι i)) m) :=
    .branch (.load (.port i))
      (.store (.port i) (.lit (.pair (.bool m) (.bool true))))
      (.store (.port i) (.lit (.pair (.bool m) (.bool false))))
  exact .branch (.load (.port i)) (.seq (src true) (label true)) (.seq (src false) (label false))

theorem dropProvider_source (i : Fin n) :
    Source (fun ι : Fin n → Loc => dropProvider (.loc (ι i))) := by
  unfold dropProvider
  cmd_source

private theorem pick (lib : Bool → Cmd Loc) (bit : h.get d = some (.bool m)) :
    reportBy (.loc d) lib h = (lib m ;; recordProvider (.loc d) m) h := by
  have read : load (val (.loc d)) h = some (.bool m) := bit
  rw [reportBy,branch,read]
  cases m <;> rfl

private theorem output (m : Bool) (bit : h.get d = some (.bool b)) :
    let z := Value.loc d
    let v := Value.pair (.bool m) (.bool b) (Loc := Loc)
    recordProvider z m h = [cmd| *z := v] h := by
  intro z v
  have read : load (val z) h = some (.bool b) := bit
  rw [recordProvider,branch,read]
  cases b <;> rfl

private theorem decode (bit : h.get d = some (.pair (.bool m) (.bool b))) :
    dropProvider (.loc d) h = [cmd| *#(Value.loc d) := #(Value.bool b)] h := by
  funext a z
  cases m <;> cases b <;> simp [dropProvider,store,select,equal,load,val,bit]

private theorem encode_at (d : Loc) (m b : Bool) (Q : HCtx Loc) :
    let z := Value.loc d
    Triple (Resource (pt z (.bool b)) Q) (recordProvider z m)
      (Resource (pt z (.pair (.bool m) (.bool b))) Q) := by
  intro z
  apply (reset_slot z (.bool b) (.pair (.bool m) (.bool b)) Q).congr
  exact fun _ own _ i => (output m (Settlement.decision_read own i)).symm

theorem drop_at (d : Loc) (m b : Bool) (Q : HCtx Loc) :
    let z := Value.loc d
    Triple (Resource (pt z (.pair (.bool m) (.bool b))) Q) (dropProvider z)
      (Resource (pt z (.bool b)) Q) := by
  intro z
  apply (reset_slot z (.pair (.bool m) (.bool b)) (.bool b) Q).congr
  exact fun _ own _ i => (decode (m := m) (b := b) (Settlement.decision_read own i)).symm

private theorem restore (m : Bool) (bit : h.get d = some (.bool b)) :
    (recordProvider (.loc d) m ;; dropProvider (.loc d)) h = Cmd.skip h := by
  let v : Value Loc := .pair (.bool m) (.bool b)
  funext a z
  have step (y) : recordProvider (.loc d) m h a y ↔ y = some (h.put d (some v)) := by
    rw [output m bit]
    simp [v,store,slot,val,bit]
  apply propext
  rw [seq_single _ step,decode (m := m) (b := b) (Heap.get_put _ _ _)]
  simp only [store,slot,val,Heap.get_put,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,Heap.put_put,Heap.put_same bit]
  rfl


private theorem stamped {a : Allocator Loc} {g : Heap Loc}
    (run : recordProvider (.loc d) m h a (some g)) :
    ∃ b, g.get d = some (.pair (.bool m) (.bool b)) := by
  by_cases e : ∃ b, h.get d = some (.bool b)
  · obtain ⟨b,v⟩ := e
    rw [output m v] at run
    simp [store,slot,val,v] at run
    exact ⟨b,by simp [run]⟩
  exact False.elim (by
    change branch (load (val (.loc d))) _ _ _ _ _ at run
    have invalid : ∀ b, load (val (.loc d)) h ≠ some (.bool b) := fun b bit => e ⟨b,bit⟩
    cases (branch_fault invalid _ _ _ _).mp run)

/-- No private-root premise is needed. On a successful deployed
test, removing the provider from the report gives the ordinary
dispatch at each allowed input and policy, before any suffix. -/
theorem reportBy_erase (lib : Bool → Cmd Loc)
    (test : Triple P (reportBy (.loc d) lib) Q)
    (p : P s) (i : s.has h) :
    let z := Value.loc d
    (reportBy z lib ;; dropProvider z) h =
      [cmd| if: *z then {lib true} else {lib false}] h := by
  intro z
  obtain ⟨_,out,_⟩ := test.run (spread_sees _) p
  have bit : ∃ b, h.get d = some (.bool b) := by
    apply Classical.byContradiction
    intro no
    have bad : ∀ b, load (val z) h ≠ some (.bool b) := fun b v => no ⟨b,v⟩
    exact step_safe out (a := Allocator.allFree) (x := h) ⟨h,i,rfl⟩
      ((branch_fault bad _ _ _ _).mpr rfl)
  obtain ⟨b,read⟩ := bit
  have selected : [cmd| if: *z then {lib true} else {lib false}] h = lib b h := by
    rw [branch,show load (val z) h = some (.bool b) from read]
    cases b <;> rfl
  rw [selected]
  have good : ∀ a g, lib b h a (some g) → ∃ w, g.get d = some (.bool w) := by
    intro a g x
    have safe := step_safe out (a := a) (x := h) ⟨h,i,rfl⟩
    rw [pick lib read] at safe
    apply Classical.byContradiction
    intro no
    have bad : ∀ w, load (val z) g ≠ some (.bool w) := fun w v => no ⟨w,v⟩
    exact safe (seq_fault.mpr (.inr ⟨g,x,(branch_fault bad _ _ a none).mpr rfl⟩))
  change extend (dropProvider z) (reportBy (.loc d) lib h) = _
  rw [pick lib read]
  change ((lib b ;; recordProvider (.loc d) b) ;; dropProvider (.loc d)) h = _
  rw [seq_assoc]
  have eq : (lib b ;; (recordProvider (.loc d) b ;; dropProvider (.loc d))) h =
      (lib b ;; Cmd.skip) h := by
    funext a o
    apply propext
    simp only [seq,extend_apply,Outcome.bind_mem]
    apply or_congr Iff.rfl
    apply exists_congr
    intro g
    apply and_congr_right
    intro v
    obtain ⟨w,bit⟩ := good a g v
    exact Iff.of_eq (congrFun (congrFun (restore b bit) a) o)
  rw [eq]
  funext a
  change (lib b h a >>= pure) = lib b h a
  rw [bind_pure]


/-- A single installed test checks both providers and both decision
classes per provider. Each result may have its own joint assertion
on the rest of the heap. The selector need not survive the call. -/
theorem reportBy_iff (lib : Bool → Cmd Loc)
    (d : Loc) (P : HCtx Loc) (B : Bool → Bool → HCtx Loc) :
    let z := Value.loc d
    let label := fun m b => Resource (pt z (.pair (.bool m) (.bool b))) (B m b)
    let plain := fun m b => Resource (pt z (.bool b)) (B m b)
    Triple (Sep P (Atom (fun f => ∃ m, pt z (.bool m) f))) (reportBy z lib)
      (SumOf fun m => Plus (label m true) (label m false)) ↔
      ∀ m, Triple (Resource (pt z (.bool m)) P) (lib m)
        (Plus (plain m true) (plain m false)) := by
  intro z label plain
  let A := fun m => Resource (pt z (.bool m)) P
  let C := fun m => Plus (label m true) (label m false)
  have noCross : ∀ i r, A i r → ∀ j t, C j t → ∀ a h g,
      r.has h → reportBy z lib h a (some g) → t.has g → i = j := by
    intro i r p j t v a h g x run u
    rw [pick lib (Settlement.decision_read p x)] at run
    obtain ⟨_,_,w⟩ := seq_normal.mp run
    obtain ⟨b,k⟩ := stamped w
    obtain ⟨l,f,rfl,yes,no⟩ := plus_iff.mp v
    rcases u with hi|hi
    · exact Value.bool.inj (Value.pair.inj
        (Option.some.inj (k.symm.trans (Settlement.decision_read yes hi)))).1
    · exact Value.bool.inj (Value.pair.inj
        (Option.some.inj (k.symm.trans (Settlement.decision_read no hi)))).1
  refine (selector_iff d Value.bool noCross).trans ?_
  constructor
  · intro tests m
    have back := (drop_at d m true (B m true)).plus (drop_at d m false (B m false))
    apply ((tests m).bind back).congr
    intro s p h i
    rw [reportBy_erase lib (tests m) p i]
    have read : load (val z) h = some (.bool m) := Settlement.decision_read p i
    rw [branch,read]
    cases m <;> rfl
  · intro calls m
    have write := (encode_at d m true (B m true)).plus (encode_at d m false (B m false))
    apply ((calls m).bind write).congr
    exact fun _ p _ i => (pick lib (Settlement.decision_read p i)).symm

end
end CSL.Cmd
