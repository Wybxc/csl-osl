import CSL.Steps
import CSL.Opacity
import CSL.Witness

/-! Regression tests on source expressions, including exact heap effects.
An aliasing write distinguishes right-to-left evaluation from the reverse. -/
namespace CSL.HeapLang.Tests
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

-- These are elaboration checks in addition to the semantic non-definability theorems.
example (_p : Loc) (_f : Value Loc → Value Loc) (_k : Value Loc → Comp Loc) : True := by
  fail_if_success
    let _ : Expr Loc := [heap| #(Value.loc _p)]
  fail_if_success
    let _ : Expr Loc := [heap| let: x := ref #() in #(_f x)]
  fail_if_success
    let _ : Expr Loc := [heap| {ret _f}]
  fail_if_success
    let _ : Expr Loc := [heap| {input _k}]
  fail_if_success
    let _ : Expr Loc := [heap| let: x := ref #() in {Raw.val (Value.loc _p)}]
  trivial

private theorem assign {p : Loc} {h : Heap Loc} {old : Value Loc}
    (e : h.get p = some old) (v w : Value Loc) (a : Allocator Loc) (z) :
    (Raw.store (Raw.val (.loc p)) (Raw.val w)).run (v,h) a z ↔
      z = some (.unit,h.put p (some w)) := by
  rw [Raw.store_val]; exact access_hit e _ _ _ _

private theorem changeThen {p : Loc} {h : Heap Loc} {old : Value Loc}
    (e : h.get p = some old) (v w : Value Loc) (a : Allocator Loc) (z) :
    (Raw.letIn (Raw.store (Raw.val (.loc p)) (Raw.val (.int 1)))
      fun _ => Raw.val w).run (v,h) a z ↔ z = some (w,h.put p (some (.int 1))) :=
  Raw.let_step _ (assign e v _ a) z

theorem store_order (p : Loc) (h : Heap Loc) (e : h.get p = some (.int 7))
    (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| (x <- #1 ;; x) <- !x]) (.loc p,h) a z ↔
      z = some (.unit,h) := by
  change (Raw.store (Raw.letIn (Raw.store (Raw.val (.loc p)) (Raw.val (.int 1)))
    fun _ => Raw.val (.loc p)) (Raw.load (Raw.val (.loc p)))).run (.loc p,h) a z ↔ _
  have r (u) : (Raw.load (Raw.val (.loc p))).run (.loc p,h) a u ↔ u = some (.int 7,h) := by
    rw [Raw.load_val]; exact read_hit e _ _ _
  rw [Raw.store_step r (changeThen e _ (.loc p) a)]
  change write (.loc p) (.int 7) (.loc p,h.put p (some (.int 1))) a z ↔ _
  rw [write,access_hit (Heap.get_put ..)]
  simp [Heap.put_same e]

theorem arithmetic_order (p : Loc) (h : Heap Loc) (e : h.get p = some (.int 7))
    (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| !x - (x <- #1 ;; #0)]) (.loc p,h) a z ↔
      z = some (.int 1,h.put p (some (.int 1))) := by
  change (Raw.intOp (fun i j => .int (i-j)) (Raw.load (Raw.val (.loc p)))
    (Raw.letIn (Raw.store (Raw.val (.loc p)) (Raw.val (.int 1)))
      fun _ => Raw.val (.int 0))).run (.loc p,h) a z ↔ _
  refine Raw.intOp_step (l := Raw.load (Raw.val (.loc p))) (i := 1)
    (g := h.put p (some (.int 1))) (fun i j => .int (i-j))
    (changeThen e (.loc p) (.int 0) a) ?_ z
  rw [Raw.load_val]; exact read_hit (Heap.get_put ..) _ _

theorem pair_order (p : Loc) (h : Heap Loc) (e : h.get p = some (.int 7))
    (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| (!x, (x <- #1 ;; x))]) (.loc p,h) a z ↔
      z = some (.pair (.int 1) (.loc p),h.put p (some (.int 1))) := by
  change (Raw.binary Value.pair (Raw.load (Raw.val (.loc p)))
    (Raw.letIn (Raw.store (Raw.val (.loc p)) (Raw.val (.int 1)))
      fun _ => Raw.val (.loc p))).run (.loc p,h) a z ↔ _
  refine Raw.binary_step (l := Raw.load (Raw.val (.loc p))) (t := (.int 1,h.put p (some (.int 1))))
    Value.pair (changeThen e (.loc p) (.loc p) a) ?_ z
  rw [Raw.load_val]; exact read_hit (Heap.get_put ..) _ _

theorem lexical (w : Value Loc) (h : Heap Loc) :
    fromInput (fun x => [heap| let: y := x in #7 ;; let: x := #2 in (y,x)]) (w,h) =
      pure (.pair w (.int 2),h) := by
  change (Raw.letIn (Raw.val w) fun y => Raw.letIn (Raw.val (.int 7)) fun _ =>
    Raw.letIn (Raw.val (.int 2)) fun x => Raw.binary Value.pair (Raw.val y) (Raw.val x)).run
    (w,h) = _
  simp only [Raw.let_val,Raw.binary_val]
  rfl

theorem invalid_if {v : Value Loc} (e : ¬ ∃ b, v = .bool b)
    (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| if: x then #1 else #2]) (v,h) a z ↔ z = none := by
  change (Raw.ifThenElse (Raw.val v) (Raw.val (.int 1)) (Raw.val (.int 2))).run _ _ _ ↔ _
  rw [Raw.if_invalid e]; rfl

theorem invalid_while {v : Value Loc} (e : ¬ ∃ b, v = .bool b)
    (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| while: x do #()]) (v,h) a z ↔ z = none := by
  change (Raw.whileDo (Raw.val v) (Raw.val .unit)).run _ _ _ ↔ _
  rw [Raw.while_invalid e]; rfl

theorem invalid_arith (p : Loc) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| x + #1]) (.loc p,h) a z ↔ z = none := by
  change (Raw.intOp (fun i j => .int (i+j)) (Raw.val (.loc p)) (Raw.val (.int 1))).run _ _ _ ↔ _
  simp only [Raw.intOp,Raw.let_val]; rfl

/-- Invalidity at the second test must not disappear at the loop boundary. -/
theorem later_fault {p : Loc} {h : Heap Loc} (e : h.get p = some (.bool true))
    (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| while: !x do x <- #0]) (.loc p,h) a z ↔ z = none := by
  let test := Raw.load (Raw.val (.loc p))
  let body := Raw.store (Raw.val (.loc p)) (Raw.val (.int 0))
  change (Raw.whileDo test body).run (.loc p,h) a z ↔ _
  have t (u) : test.run (.loc p,h) a u ↔ u = some (.bool true,h) := by
    unfold test; rw [Raw.load_val]; exact read_hit e _ _ _
  rw [Raw.while_step _ t,ite_eq_left rfl]
  have step (u) : body.run (.bool true,h) a u ↔ u = some (.unit,h.put p (some (.int 0))) :=
    assign e _ _ a u
  rw [seq_single _ step,Raw.while_unfold,Raw.whileStep]
  unfold test
  rw [Raw.load_val,seq_single _ (read_hit (Heap.get_put ..) _ a)]
  rfl

theorem mixed_condition (x : Row Loc) (a : Allocator Loc) (z) :
    ([heap| if: {choose [heap| #true] [heap| #0]} then #7 else #9] : Expr Loc).run x a z ↔
      z = some (.int 7,x.2) ∨ z = none := by
  let f : Comp Loc := branch Raw.isTrue (constVal (.int 7)) (Raw.onFalse (constVal (.int 9)))
  change ((choose (bool true) (int 0)).run ;; f) x a z ↔ _
  rw [choose_run,seq,extend_apply,Outcome.bind_mem]
  simp only [either_eval]
  change ((z = none ∧ (none = some (Value.bool true,x.2) ∨ none = some (Value.int 0,x.2))) ∨
    ∃ y, (some y = some (.bool true,x.2) ∨ some y = some (.int 0,x.2)) ∧ f y a z) ↔ _
  simp only [reduceCtorEq,false_or,and_false,Option.some.injEq,or_and_right,
    exists_or,exists_eq_left]
  rfl

theorem skip_fault (x : Row Loc) :
    ([heap| if: #false then !#0 else #()] : Expr Loc).run x = pure (.unit,x.2) := by
  change (Raw.ifThenElse (Raw.val (.bool false)) (Raw.load (Raw.val (.int 0)))
    (Raw.val .unit)).run x = _
  rw [Raw.if_bool]; rfl


/-- The first guarded body can fault even though another test result
returns normally. Dropping the whole true branch would lose that fault. -/
theorem mixed_while (x : Row Loc) (a : Allocator Loc) (z) :
    ([heap| while: {choose [heap| #true] [heap| #false]} do !#0] : Expr Loc).run x a z ↔
      z = some (.unit,x.2) ∨ z = none := by
  let t := (choose (bool true) (bool false) : Expr Loc).eval 0 (fun _ => .unit)
  let d := Raw.load (Raw.val (.int 0 : Value Loc))
  have bad (y : Row Loc) (w) : d.run y a w ↔ w = none := by
    unfold d; rw [Raw.load_val]; rfl
  have test (w) : t.run x a w ↔ w = some (.bool true,x.2) ∨ w = some (.bool false,x.2) := by
    change (choose (bool true) (bool false)).run x a w ↔ _
    rw [choose_run,either_eval]; rfl
  change (Raw.whileDo t d).run x a z ↔ _
  have back (y : Row Loc) (_ : t.run x a (some y)) (_ : Raw.isTrue y.1 = true)
      (r : Row Loc) (g : d.run y a (some r)) : r.2 = x.2 := by
    have e := (bad _ _).mp g; contradiction
  rw [Raw.while_restored t d x a back,Raw.whileStep,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,m⟩|⟨y,u,g⟩)
    · rcases (test _).mp m with e|e <;> contradiction
    rcases (test _).mp u with e|e <;> cases Option.some.inj e
    · change (d.run (.bool true,x.2) a >>= fun r => bottom r a) z at g
      rcases (Outcome.bind_mem ..).mp g with ⟨e,_⟩ | ⟨_,_,e⟩
      · exact .inr e
      · exact False.elim e
    · exact .inl g
  · rintro (u|u)
    · exact .inr ⟨_,(test _).mpr (.inr rfl),u⟩
    · refine .inr ⟨_,(test _).mpr (.inl rfl),?_⟩
      change (d.run (.bool true,x.2) a >>= fun r => bottom r a) z
      exact (Outcome.bind_mem ..).mpr (.inl ⟨u,(bad _ _).mpr rfl⟩)

end
end CSL.HeapLang.Tests
