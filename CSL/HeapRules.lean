import CSL.HeapWhile

/-! Equations for reasoning about lexical expressions with the existing
Triple. In particular, the rules below neither bind a new input at a
triple nor require callers to supply a proof of locality. -/
namespace CSL.HeapLang.Raw
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {F : HProp Loc}

@[ext] theorem Expr.ext {e f : Expr Loc} (h : e.run = f.run) : e = f := by
  cases e; cases f; cases h; rfl

@[simp] theorem let_val (v : Value Loc) (k : Value Loc → Expr Loc) : letIn (val v) k = k v := by
  apply Expr.ext; funext x
  change (pure (v,x.2) >>= input (fun u => (k u).run)) = (k v).run x
  rw [pure_bind]
  exact (k v).closed v x.1 x.2

theorem let_run (e : Expr Loc) (k : Value Loc → Expr Loc) :
    (letIn e k).run = e.run ;; input fun v => (k v).run := rfl

theorem let_assoc (e : Expr Loc) (k f : Value Loc → Expr Loc) :
    letIn (letIn e k) f = letIn e (fun v => letIn (k v) f) := by
  apply Expr.ext
  rw [let_run,let_run,seq_assoc,let_run]; rfl

theorem seq_run (e f : Expr Loc) :
    (letIn e fun _ => f).run = e.run ;; f.run := rfl

theorem call_val (k : Comp Loc) (h : Prog k) (u : Value Loc) :
    (call k h (val u)).run = fun x => k (u,x.2) := by
  funext x
  change (pure (u,x.2) >>= k) = _
  rw [pure_bind]

@[simp] theorem ref_val (v : Value Loc) : (ref (val v)).run = alloc v :=
  call_val _ _ _

@[simp] theorem load_val (p : Value Loc) : (load (val p)).run = read p :=
  call_val _ _ _

@[simp] theorem store_val (p w : Value Loc) : (store (val p) (val w)).run = write p w := by
  unfold store
  rw [let_val,call_val]; rfl

@[simp] theorem free_val (p : Value Loc) : (release (val p)).run = CSL.free p :=
  call_val _ _ _

@[simp] theorem binary_val (f : Value Loc → Value Loc → Value Loc) (u v : Value Loc) :
    binary f (val u) (val v) = val (f u v) := by simp [binary]

@[simp] theorem intOp_int (f : Int → Int → Value Loc) (i j : Int) :
    intOp f (val (.int i)) (val (.int j)) = val (f i j) := by
  simp [intOp]

@[simp] theorem project_pair (b : Bool) (u v : Value Loc) :
    project b (val (.pair u v)) = val (if b then u else v) := by
  simp [project]

/-- A lexical binder can use the old input rule on a whole known-value
group, even if the heaps vary. -/
theorem let_known {e : Expr Loc} {k : Value Loc → Expr Loc} {M : Ctx Loc} {w : Value Loc}
    (t : Triple P e M) (same : M ⊢ᶜ Upper (Atom fun v _ => v = w))
    (u : Triple M (k w) Q) : Triple P (letIn e k) Q :=
  t.bind (u.inputAt same)

/-- Closed code over the unit convention is also valid on arbitrary
input values with these same heaps, under an upper-bound precondition. -/
theorem ignore_input {e : Expr Loc} (t : Triple (Upper (UnitAtom F)) e Q) :
    Triple (Upper (Atom fun _ => F)) e Q := by
  have reset : Triple (Upper (Atom fun _ => F)) (constVal (Value.unit : Value Loc))
      (Upper (UnitAtom F)) := by
    apply Triple.ret
    intro r q; apply upper_atom.mpr
    rintro _ ⟨x,hx,rfl⟩; have u : F x.2 := upper_atom.mp q hx
    exact ⟨rfl,u⟩
  apply (reset.bind t).congr
  intro _ _ x _
  change (pure (Value.unit,x.2) >>= e.run) = _
  rw [pure_bind]
  exact e.closed _ _ _

section Control

theorem while_eq (test body : Expr Loc) :
    whileDo test body =
      ifThenElse test (letIn body fun _ => whileDo test body) (val Value.unit) :=
  Expr.ext (while_unfold test body)

/-- Factor an effectful condition exactly once. The result and heap
are the ones supplied to the selected branch. -/
theorem if_let (test yes no : Expr Loc) :
    ifThenElse test yes no = letIn test (fun v => ifThenElse (val v) yes no) := by
  apply Expr.ext
  rw [let_run]
  unfold ifThenElse
  change (test.run ;; branch isTrue yes.run (onFalse no.run)) = _
  apply congrArg (seq test.run)
  funext x
  simp only [input,call_val]

theorem if_val (v : Value Loc) (yes no : Expr Loc) :
    ifThenElse (val v) yes no =
      match v with
      | .bool true => yes
      | .bool false => no
      | _ => fault := by
  apply Expr.ext; funext x
  unfold ifThenElse
  simp only [call_val]
  cases v with
  | bool b =>
    cases b
    · exact no.closed _ _ _
    · exact yes.closed _ _ _
  | _ => rfl

@[simp] theorem if_bool (b : Bool) (yes no : Expr Loc) :
    ifThenElse (val (.bool b)) yes no = if b then yes else no := by
  rw [if_val]; cases b <;> rfl

theorem if_invalid {v : Value Loc} (bad : ¬ ∃ b, v = .bool b)
    (yes no : Expr Loc) : ifThenElse (val v) yes no = fault := by
  rw [if_val]
  cases v <;> first | rfl | exact False.elim (bad ⟨_,rfl⟩)

theorem while_invalid {v : Value Loc} (bad : ¬ ∃ b, v = .bool b)
    (e : Expr Loc) : whileDo (val v) e = fault := by
  rw [while_eq,if_invalid bad]

end Control
end
end CSL.HeapLang.Raw
