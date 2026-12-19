import CSL.HeapSyntax
import CSL.Scratch

/-! Exact one-step equations for clients. They retain the new heap of
the condition. An unchosen branch is never executed. -/
namespace CSL.HeapLang.Raw
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {x : Row Loc} {a : Allocator Loc}
  {test : Expr Loc} {b : Bool} {h : Heap Loc}

theorem let_step (k : Value Loc → Expr Loc) {y : Row Loc}
    (e : ∀ z, test.run x a z ↔ z = some y) (z) :
    (letIn test k).run x a z ↔ (k y.1).run y a z :=
  seq_single (input fun u => (k u).run) e z

theorem store_step {p rhs : Expr Loc} {y t : Row Loc}
    (e : ∀ z, rhs.run x a z ↔ z = some y) (u : ∀ z, p.run y a z ↔ z = some t) (z) :
    (store p rhs).run x a z ↔ write t.1 y.1 t a z := by
  unfold store; rw [let_step _ e]
  exact seq_single (input fun v => write v y.1) u z

theorem binary_step {l r : Expr Loc} {y t : Row Loc} (f : Value Loc → Value Loc → Value Loc)
    (e : ∀ z, r.run x a z ↔ z = some y) (u : ∀ z, l.run y a z ↔ z = some t) (z) :
    (binary f l r).run x a z ↔ z = some (f t.1 y.1,t.2) := by
  unfold binary; rw [let_step _ e,let_step _ u]; rfl

theorem intOp_step {l r : Expr Loc} {i j : Int} {g : Heap Loc} (op : Int → Int → Value Loc)
    (e : ∀ z, r.run x a z ↔ z = some (.int j,h))
    (u : ∀ z, l.run (.int j,h) a z ↔ z = some (.int i,g)) (z) :
    (intOp op l r).run x a z ↔ z = some (op i j,g) := by
  unfold intOp; rw [let_step _ e,let_step _ u]; rfl

theorem if_step (yes no : Expr Loc)
    (e : ∀ z, test.run x a z ↔ z = some (.bool b,h)) (z) :
    (ifThenElse test yes no).run x a z ↔ (if b then yes else no).run (.bool b,h) a z := by
  rw [if_let,let_run,seq_single _ e]
  change (ifThenElse (val (.bool b)) yes no).run _ _ _ ↔ _
  rw [if_bool]

theorem while_step (body : Expr Loc)
    (e : ∀ z, test.run x a z ↔ z = some (.bool b,h)) (z) :
    (whileDo test body).run x a z ↔
      if b then (body.run ;; (whileDo test body).run) (.bool b,h) a z
      else z = some (.unit,h) := by
  conv => lhs; rw [while_unfold,whileStep,seq_single _ e]
  cases b <;> rfl

/-- Testing a stable true condition with a skip body has no outcome at
all. An unfolding equation by itself would not suffice for this result. -/
theorem while_stuck (test : Expr Loc) (h : Heap Loc) (a : Allocator Loc)
    (e : ∀ v z, test.run (v,h) a z ↔ z = some (.bool true,h))
    (v : Value Loc) (z) : ¬ (whileDo test (val .unit)).run (v,h) a z := by
  let k : Comp Loc := fun x a' _ => x.2 ≠ h ∨ a' ≠ a
  have pre : Below (whileStep test (val .unit) k) k := by
    rintro ⟨u,g⟩ a' w t
    change g ≠ h ∨ a' ≠ a
    by_cases d : g = h
    · subst g
      right; rintro rfl
      rw [whileStep,seq_single _ (e u)] at t
      change (constVal .unit ;; k) (.bool true,h) _ w at t
      have c (y) : constVal .unit (.bool true,h) a' y ↔ y = some (.unit,h) := Iff.rfl
      rw [seq_single _ c] at t
      exact t.elim (fun m => m rfl) (fun m => m rfl)
    · exact .inl d
  intro u
  exact (while_least test _ pre (v,h) a z u).elim (fun m => m rfl) (fun m => m rfl)

end
end CSL.HeapLang.Raw
