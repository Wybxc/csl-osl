import CSL.Expression

/-! The expression loop is precisely the least fixed point of an
effectful conditional. Its implementation reuses the value iterator.
The functional below is fixed syntactically and only calls its argument. -/
namespace CSL.HeapLang.Raw
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {f g k : Comp Loc}

private theorem seq_mono (f : Comp Loc) (h : Below g k) : Below (f ;; g) (f ;; k) := by
  intro x a z u
  apply (Outcome.bind_mem (f x a) (fun y => k y a) z).mpr
  rcases (Outcome.bind_mem (f x a) (fun y => g y a) z).mp u with bad | ⟨y,p,q⟩
  · exact .inl bad
  · exact .inr ⟨y,p,h y a z q⟩

theorem seq_choice [Nonempty I] (f : Comp Loc) (ks : I → Comp Loc) :
    f ;; choice ks = choice (fun i => f ;; ks i) := by
  funext x a z; apply propext
  change _ ↔ ∃ i, (f ;; ks i) x a z
  simp only [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (bad|⟨y,h,i,u⟩)
    · obtain ⟨i⟩ := ‹Nonempty I›; exact ⟨i,.inl bad⟩
    · exact ⟨i,.inr ⟨y,h,u⟩⟩
  · rintro ⟨i,bad|⟨y,h,u⟩⟩
    · exact .inl bad
    · exact .inr ⟨y,h,i,u⟩

theorem choice_seq (fs : I → Comp Loc) (k : Comp Loc) :
    choice fs ;; k = choice (fun i => fs i ;; k) := by
  funext x a z; apply propext
  change _ ↔ ∃ i, (fs i ;; k) x a z
  simp only [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨h,i,bad⟩|⟨y,⟨i,h⟩,u⟩)
    · exact ⟨i,.inl ⟨h,bad⟩⟩
    · exact ⟨i,.inr ⟨y,h,u⟩⟩
  · rintro ⟨i,⟨h,bad⟩|⟨y,h,u⟩⟩
    · exact .inl ⟨h,i,bad⟩
    · exact .inr ⟨y,⟨i,h⟩,u⟩

/-- Evaluate the test first. The recursive computation is used only in
the true branch, after the body. -/
def whileStep (test body : Expr Loc) (k : Comp Loc) : Comp Loc :=
  test.run ;; branch isTrue (body.run ;; k) (onFalse (constVal Value.unit))

theorem whileStep_mono (test body : Expr Loc) (h : Below g k) :
    Below (whileStep test body g) (whileStep test body k) := by
  apply seq_mono
  intro x a z
  cases e : isTrue x.1
  · rw [branch_false e,branch_false e]; exact id
  · rw [branch_true e,branch_true e]; exact seq_mono _ h x a z

theorem whileStep_union [Nonempty I] (test body : Expr Loc) (ks : I → Comp Loc) :
    whileStep test body (choice ks) = choice (fun i => whileStep test body (ks i)) := by
  unfold whileStep
  have dist : branch isTrue (body.run ;; choice ks) (onFalse (constVal Value.unit)) =
      choice (fun i => branch isTrue (body.run ;; ks i) (onFalse (constVal Value.unit))) := by
    funext x a z; apply propext
    change _ ↔ ∃ i, branch isTrue (body.run ;; ks i) (onFalse (constVal Value.unit)) x a z
    cases e : isTrue x.1
    · simp only [branch_false e]; obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨fun h => ⟨i,h⟩,by rintro ⟨_,h⟩; exact h⟩
    · simp only [branch_true e,seq_choice]; rfl
  rw [dist,seq_choice]

private theorem after_turn (test body : Expr Loc) (k : Comp Loc) :
    (test.run ;; turn isTrue (body.run ;; test.run) k) ;; onFalse (constVal Value.unit) =
    whileStep test body ((test.run ;; k) ;; onFalse (constVal Value.unit)) := by
  rw [seq_assoc]; unfold whileStep
  apply congrArg (seq test.run)
  funext x
  cases e : isTrue x.1
  · rw [seq,turn_done e,branch_false e]
    exact pure_bind _ _
  · rw [seq,turn_step e,branch_true e]
    change (((body.run ;; test.run) ;; k) ;; onFalse (constVal Value.unit)) x = _
    simp only [seq_assoc]

/-- Equality of computations, including faults and empty outcomes. -/
theorem while_unfold (test body : Expr Loc) :
    (whileDo test body).run = whileStep test body (whileDo test body).run := by
  let k := loop isTrue (body.run ;; test.run)
  have eq : (whileDo test body).run =
      (test.run ;; k) ;; onFalse (constVal Value.unit) := (seq_assoc ..).symm
  rw [eq]
  calc
    _ = (test.run ;; turn isTrue (body.run ;; test.run) k) ;;
          onFalse (constVal Value.unit) := by
          exact congrArg (fun t => (test.run ;; t) ;; onFalse (constVal Value.unit))
            (loop_eq ..)
    _ = _ := after_turn ..

theorem while_least (test body : Expr Loc) (pre : Below (whileStep test body k) k) :
    Below (whileDo test body).run k := by
  let fs := approx isTrue (body.run ;; test.run)
  let exit := onFalse (constVal (Value.unit : Value Loc))
  have le (n : Nat) : Below ((test.run ;; fs n) ;; exit) k := by
    induction n with
    | zero =>
      rw [seq_assoc]
      have u : Below (fs 0 ;; exit)
          (branch isTrue (body.run ;; k) (onFalse (constVal Value.unit))) := by
        intro x a z h
        rcases (Outcome.bind_mem (fs 0 x a) (fun t => exit t a) z).mp h with
          ⟨_,bad⟩|⟨_,bad,_⟩ <;> exact bad.elim
      exact fun x a z p => pre x a z (seq_mono test.run u x a z p)
    | succ n ih =>
      change Below ((test.run ;; turn isTrue (body.run ;; test.run) (fs n)) ;;
        onFalse (constVal Value.unit)) k
      rw [after_turn]
      exact fun x a z p => pre x a z (whileStep_mono test body ih x a z p)
  change Below (test.run ;; (choice fs ;; exit)) k
  rw [← seq_assoc,seq_choice,choice_seq]
  exact fun x a z h => by obtain ⟨n,p⟩ := h; exact le n x a z p

/-- Any chain built by the displayed recursion starts with the bottom
program and consists entirely of programs. Its union is the expression. -/
theorem while_approximants (test body : Expr Loc) (fs : Nat → Comp Loc)
    (base : fs 0 = bottom) (next : ∀ n, fs (n+1) = whileStep test body (fs n)) :
    (∀ n, Prog (fs n)) ∧ (whileDo test body).run = choice fs := by
  constructor
  · intro n
    induction n with
    | zero => rw [base]; exact .bottom
    | succ n ih =>
      rw [next]
      exact .seq test.program (.branch _ (.seq body.program ih) (onFalse_prog (.constVal _)))
  · have le : Below (whileDo test body).run (choice fs) := by
      apply while_least
      rw [whileStep_union]
      rintro x a z ⟨n,h⟩
      exact ⟨n+1,by rw [next]; exact h⟩
    have ge (n : Nat) : Below (fs n) (whileDo test body).run := by
      induction n with
      | zero => rw [base]; exact fun _ _ _ h => h.elim
      | succ n ih =>
        rw [next,while_unfold test body]
        exact whileStep_mono test body ih
    funext x a z; apply propext
    exact ⟨le x a z,by rintro ⟨n,h⟩; exact ge n x a z h⟩


/-- If every completed continuation returns to the initial heap,
a single test and guarded body capture the entire least fixed point.
The first test may have several answers or fault. A failing body still
contributes its fault, and the false test keeps its own output heap. -/
theorem while_restored (test body : Expr Loc) (x : Row Loc) (a : Allocator Loc)
    (back : ∀ y, test.run x a (some y) → isTrue y.1 = true →
      ∀ w, body.run y a (some w) → w.2 = x.2) (z) :
    (whileDo test body).run x a z ↔ whileStep test body bottom x a z := by
  constructor
  · let k : Comp Loc := fun y b r => y.2 = x.2 → b = a → whileStep test body bottom x a r
    have pre : Below (whileStep test body k) k := by
      rintro ⟨v,h⟩ b r u (eq : h = x.2) rfl
      subst h
      rw [whileStep,seq,test.closed v x.1 x.2,extend_apply,Outcome.bind_mem] at u
      rw [whileStep,seq,extend_apply,Outcome.bind_mem]
      rcases u with bad | ⟨y,t,g⟩
      · exact .inl bad
      cases e : isTrue y.1
      · rw [branch_false e] at g
        exact .inr ⟨y,t,by rw [branch_false e]; exact g⟩
      · rw [branch_true e,seq,extend_apply,Outcome.bind_mem] at g
        rcases g with bad | ⟨w,m,p⟩
        · refine .inr ⟨y,t,?_⟩
          rw [branch_true e,seq,extend_apply,Outcome.bind_mem]
          exact .inl bad
        · exact p (back y t e w m) rfl
    exact fun u => while_least test body pre x a z u rfl rfl
  · conv => rhs; rw [while_unfold]
    exact whileStep_mono test body (fun _ _ _ h => False.elim h) x a z

end
end CSL.HeapLang.Raw
