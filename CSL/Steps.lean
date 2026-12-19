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



/-- Split a nondeterministic Boolean test which returns on its initial
heap. Neither answer is required to exist. -/
theorem if_cases (yes no : Expr Loc)
    (safe : ∀ z, test.run x a z → ∃ b, z = some (.bool b,x.2)) (z) :
    (ifThenElse test yes no).run x a z ↔
      (test.run x a (some (.bool true,x.2)) ∧ yes.run x a z) ∨
      (test.run x a (some (.bool false,x.2)) ∧ no.run x a z) := by
  rw [if_let,let_run,seq,extend_apply,Outcome.bind_mem]
  have pick (b : Bool) :
      (ifThenElse (val (.bool b)) yes no).run (.bool b,x.2) a z ↔
        (if b then yes else no).run x a z := by
    rw [if_bool,(if b then yes else no).closed (.bool b) x.1 x.2]
  constructor
  · rintro (⟨_,bad⟩|⟨y,u,h⟩)
    · obtain ⟨_,e⟩ := safe _ bad; contradiction
    obtain ⟨b,e⟩ := safe _ u
    cases Option.some.inj e
    cases b
    · exact .inr ⟨u,(pick false).mp h⟩
    · exact .inl ⟨u,(pick true).mp h⟩
  · rintro (⟨u,h⟩|⟨u,h⟩)
    · exact .inr ⟨_,u,(pick true).mpr h⟩
    · exact .inr ⟨_,u,(pick false).mpr h⟩

/-- An empty body can re-try a Boolean test that restores its heap.
There is an exit exactly when the first test can return false. -/
theorem while_skip (safe : ∀ z, test.run x a z → ∃ b, z = some (.bool b,x.2)) (z) :
    (whileDo test (val .unit)).run x a z ↔
      test.run x a (some (.bool false,x.2)) ∧ z = some (.unit,x.2) := by
  have back (y : Row Loc) (u : test.run x a (some y)) (_ : isTrue y.1 = true)
      (w : Row Loc) (g : (val .unit).run y a (some w)) : w.2 = x.2 := by
    obtain ⟨_,e⟩ := safe _ u
    cases Option.some.inj e
    cases Option.some.inj g
    rfl
  rw [while_restored test _ x a back,whileStep,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,bad⟩|⟨y,t,h⟩)
    · obtain ⟨_,e⟩ := safe _ bad
      contradiction
    obtain ⟨b,e⟩ := safe _ t
    cases Option.some.inj e
    cases b
    · exact ⟨t,h⟩
    · change (constVal .unit ;; bottom) (.bool true,x.2) a z at h
      rw [seq,extend_apply,Outcome.bind_mem] at h
      rcases h with ⟨_,e⟩|⟨_,_,e⟩
      · cases e
      · exact False.elim e
  · rintro ⟨t,h⟩
    exact .inr ⟨_,t,h⟩

/-- Testing a stable true condition with a skip body has no outcome at
all. An unfolding equation by itself would not suffice for this result. -/
theorem while_stuck (test : Expr Loc) (h : Heap Loc) (a : Allocator Loc)
    (e : ∀ v z, test.run (v,h) a z ↔ z = some (.bool true,h))
    (v : Value Loc) (z) : ¬ (whileDo test (val .unit)).run (v,h) a z := by
  have safe (w) (u : test.run (v,h) a w) : ∃ b, w = some (.bool b,h) :=
    ⟨true,(e v w).mp u⟩
  rw [while_skip safe,e]
  simp

end
end CSL.HeapLang.Raw
