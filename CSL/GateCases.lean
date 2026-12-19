import CSL.Gate
import CSL.Steps

/-! Two interchangeable first-order filters. The flag pointer is supplied
separately from the request. A successful filter returns the original request. -/
namespace CSL.Gate
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

def check (p : Loc) : Comp Loc :=
  withParam (fun flag x => [heap| if: !flag then x else {diverge}]) (.loc p)

def spin (p : Loc) : Comp Loc :=
  withParam (fun flag x =>
    [heap| (while: (if: !flag then #false else #true) do #()) ;; x]) (.loc p)

/-- On installed Boolean flags, compare with the value-guarded core.
Malformed flags are deliberately outside this equivalence. -/
theorem check_eval (p : Loc) (x : Row Loc) (h : installed p x.2) (a : Allocator Loc) (z) :
    check p x a z ↔ flagged p true x.2 ∧ z = some x := by
  obtain ⟨v,f⟩ := x
  obtain ⟨b,hb⟩ := h
  change f.get p = some (.bool b) at hb
  change (Raw.ifThenElse (Raw.load (Raw.val (.loc p))) (Raw.val v) Raw.diverge).run
    (v,f) a z ↔ f.get p = some (.bool true) ∧ _
  rw [Raw.if_step _ _ (by rw [Raw.load_val]; exact read_hit hb v a :
    ∀ w, (Raw.load (Raw.val (.loc p))).run (v,f) a w ↔ w = some (.bool b,f)),hb]
  cases b <;> simp [Raw.val,Raw.diverge,bottom,constVal,ret] <;> rfl

theorem check_core (p : Loc) (x : Row Loc) (h : installed p x.2) :
    check p x = (read (.loc p) ;; branch Raw.isTrue (constVal x.1) bottom) x := by
  funext a z; apply propext
  rw [check_eval p x h]
  obtain ⟨b,e⟩ := h
  rw [seq_single _ (read_hit e x.1 a)]
  change x.2.get p = some (.bool true) ∧ _ ↔ _
  change x.2.get p = some (.bool b) at e
  rw [e]
  cases b <;> simp [branch,input,Raw.isTrue,bottom,constVal,ret] <;> rfl

private def test (p : Loc) : Raw.Expr Loc :=
  Raw.ifThenElse (Raw.load (Raw.val (.loc p))) (Raw.val (.bool false)) (Raw.val (.bool true))

private theorem test_eval (p : Loc) (h : Heap Loc) {b : Bool} (e : h.get p = some (.bool b))
    (a : Allocator Loc) (v : Value Loc) (z) :
    (test p).run (v,h) a z ↔ z = some (.bool (!b),h) := by
  unfold test
  rw [Raw.if_step _ _ (by rw [Raw.load_val]; exact read_hit e v a :
    ∀ w, (Raw.load (Raw.val (.loc p))).run (v,h) a w ↔ w = some (.bool b,h))]
  cases b <;> rfl

theorem spin_eval (p : Loc) (x : Row Loc) (h : installed p x.2) (a : Allocator Loc) (z) :
    spin p x a z ↔ flagged p true x.2 ∧ z = some x := by
  obtain ⟨v,f⟩ := x
  obtain ⟨b,hb⟩ := h
  change f.get p = some (.bool b) at hb
  change ((Raw.whileDo (test p) (Raw.val .unit)).run ;; constVal v) (v,f) a z ↔
    f.get p = some (.bool true) ∧ _
  rw [hb]
  cases b with
  | true =>
    have u (w) : (Raw.whileDo (test p) (Raw.val .unit)).run (v,f) a w ↔
        w = some (.unit,f) := Raw.while_step _ (test_eval p f hb a v) w
    rw [seq_single _ u, and_iff_right rfl]
    rfl
  | false =>
    have u := Raw.while_stuck (test p) f a (test_eval p f hb a) v
    rw [seq,extend_apply,Outcome.bind_mem]
    simp [u]

theorem spin_ok (p : Loc) : Filter p (spin p) :=
  ⟨withParam_prog _ _,fun P => Triple.selectRows P (spin_eval p)⟩

theorem check_ok (p : Loc) : Filter p (check p) :=
  ⟨withParam_prog _ _,fun P => Triple.selectRows P (check_eval p)⟩

end
end CSL.Gate
