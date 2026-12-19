import CSL.Lift
import CSL.HeapRules

/-! Replacing a computation in a larger program. A row that can fault
under some allocator has no obligation. At all other rows the full
policy-indexed behavior, including possible silence, must agree.
This is a theorem about substitution, not a program constructor. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {f g d c k : Comp Loc}
  {P Q : Ctx Loc}

/-- The candidate g may replace the reference f. See SameInput for
necessity using only ordinary contracts and a fixed comparison. -/
def Refines (g f : Comp Loc) : Prop :=
  ∀ x, (∀ a, ¬ f x a none) → g x = f x

theorem Refines.refl (f : Comp Loc) : Refines f f := fun _ _ => rfl

theorem Refines.trans (h : Refines g f) (t : Refines f c) : Refines g c := by
  intro x p
  have e := t x p
  exact (h x (by rw [e]; exact p)).trans e

/-- Only safety is reduced to a single policy. Results in the conclusion
are still equal as functions of the original allocator. -/
theorem Refines.iff_allFree (hf : Prog f) :
    Refines g f ↔ ∀ x, ¬ f x .allFree none → g x = f x :=
  ⟨fun h x p => h x (fun _ u => p (hf.allFree u)),fun h x p => h x (p _)⟩

theorem Refines.triple (h : Refines g f) (t : Triple P f Q) : Triple P g Q := by
  apply t.congr
  intro r p x hx
  symm; apply h
  intro a
  obtain ⟨_,m,_⟩ := t _ ⟨r,spread_sees r,p⟩
  exact step_safe m (a := a) (x := x) ⟨x,hx,rfl⟩

/-- At any reached intermediate row a fault under *any* policy would
combine with that path at allFree. No policy change is made in bind. -/
theorem Refines.seq (first : Refines g f) (last : Refines d c)
    (hf : Prog f) (hc : Prog c) : Refines (g ;; d) (f ;; c) := by
  intro x p
  have left := first x (fun a h => p a (seq_fault.mpr (.inl h)))
  have right {a y} (u : f x a (some y)) : d y = c y := by
    apply last
    intro b bad
    exact p .allFree (seq_fault.mpr (.inr ⟨y,hf.allFree u,hc.allFree bad⟩))
  funext a z; apply propext
  simp only [CSL.seq,extend_apply,Outcome.bind_mem,left]
  apply or_congr Iff.rfl
  apply exists_congr; intro y
  apply and_congr_right; intro m
  rw [right m]

theorem Refines.choice {u v : I → Comp Loc} (h : ∀ i, Refines (u i) (v i)) :
    Refines (CSL.choice u) (CSL.choice v) := by
  intro x p
  funext a z; apply propext
  apply exists_congr; intro i
  rw [h i x (fun b t => p b ⟨i,t⟩)]

theorem Refines.either (h : Refines g f) (t : Refines d c) :
    Refines (CSL.either g d) (CSL.either f c) := by
  apply Refines.choice
  intro i; cases i
  · exact t
  · exact h

theorem Refines.input {u v : Value Loc → Comp Loc} (h : ∀ w, Refines (u w) (v w)) :
    Refines (CSL.input u) (CSL.input v) := fun x => h x.1 x

theorem Refines.branch (h : Refines g f) (t : Refines d c) (b : Value Loc → Bool) :
    Refines (CSL.branch b g d) (CSL.branch b f c) := by
  apply Refines.input
  intro w; split
  · exact h
  · exact t

theorem Refines.loop (h : Refines g f) (hf : Prog f) (b : Value Loc → Bool) :
    Refines (CSL.loop b g) (CSL.loop b f) := by
  apply Refines.choice
  intro n
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (h.seq ih hf (hf.approx b n)).branch (.refl _) b

open HeapLang.Raw in
theorem Refines.whileDo {u v a b : HeapLang.Raw.Expr Loc}
    (test : Refines u.run v.run) (body : Refines a.run b.run) :
    Refines (whileDo u a).run (whileDo v b).run := by
  have ht := Prog.seq b.program v.program
  have ht' := ht.loop isTrue
  have stop := onFalse_prog (Prog.constVal (Loc := Loc) .unit)
  exact test.seq (((body.seq test b.program v.program).loop ht isTrue).seq (.refl _) ht' stop)
    v.program (.seq ht' stop)

open HeapLang.Raw in
theorem Refines.letIn {u v : HeapLang.Raw.Expr Loc} {a b : Value Loc → HeapLang.Raw.Expr Loc}
    (arg : Refines u.run v.run) (body : ∀ w, Refines (a w).run (b w).run) :
    Refines (letIn u a).run (letIn v b).run := by
  rw [let_run,let_run]
  exact arg.seq (.input body) v.program (.input (fun w => (b w).program))

end
end CSL
