import CSL.Judgment
import CSL.Bind

/-! Rules for the effectful test in the surface language. A test can
change the heap. The branch receives its output heap and the lexical
input value. The last false test of a loop also takes effect. -/
namespace CSL
open HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {C : Ctx Loc}
  {p : Value Loc} {F G H : HProp Loc} {test yes no body : Var → Expr Loc}

theorem HeapLang.fromInput_if (test yes no : Var → Expr Loc) :
    fromInput (fun x => ifThenElse (test x) (yes x) (no x)) =
      input fun p => fromInput test ;; branch Raw.isTrue
        (constVal p ;; fromInput yes) (Raw.onFalse (constVal p ;; fromInput no)) := by
  funext ⟨p,h⟩
  simp only [fromInput,input,ifThenElse]
  generalize yes _ = u
  generalize no _ = w
  have restore (k : Expr Loc) :
      (constVal p ;; input fun v => (k.eval 1 (fun _ => v)).run) =
        (k.eval 1 (fun _ => p)).run := by
    funext x
    change (pure (p,x.2) >>= _) = _
    rw [pure_bind]
    exact Raw.Expr.closed _ _ _ _
  rw [restore,restore]
  rfl

/-- One result value for the whole contribution. The initial heap
assertion and the one at branch entry may be completely different. -/
theorem Triple.ifAt {b : Bool}
    (t : [csl| x : (v. v = p ∧ F) ⊢ {test x} : (v. v = .bool b ∧ G)])
    (u : [csl| x : (v. v = p ∧ G) ⊢ {(cond b yes no) x} : C]) :
    [csl| x : (v. v = p ∧ F) ⊢ if: {test x} then {yes x} else {no x} : C] := by
  rw [fromInput_if]
  apply Triple.inputAt (v := p) _ (fun _ h => upper_atom.mpr fun x a => ((h x).mp a).1)
  apply t.bind
  apply ((Triple.retAt (.bool b) G (fun _ => p)).bind u).congr
  intro r a x m
  have e : x.1 = .bool b := ((a x).mp m).1
  rcases x with ⟨v,h⟩
  change v = _ at e
  subst v
  cases b <;> rfl

theorem HeapLang.fromInput_while (test body : Var → Expr Loc) :
    fromInput (fun x => whileDo (test x) (body x)) =
      fromInput (fun x => ifThenElse (test x)
        (thenDo (body x) (whileDo (test x) (body x))) unit) := by
  funext x
  simp only [fromInput,input,whileDo,ifThenElse,thenDo,unit]
  rw [Raw.while_unfold]
  rfl

/-- A sufficient countdown rule with ordinary expression judgments.
The body hands the lexical variable back to the next test. -/
theorem Triple.whileAt {I J : Nat → HProp Loc} (n : Nat)
    (stop : [csl| x : (v. v = p ∧ I 0) ⊢ {test x} : (v. v = .bool false ∧ H)])
    (step : ∀ i, i < n → [csl| x : (v. v = p ∧ I (i+1)) ⊢ {test x} :
      (v. v = .bool true ∧ J i)])
    (run : ∀ i, i < n → [csl| x : (v. v = p ∧ J i) ⊢ {body x} ;; x : (v. v = p ∧ I i)]) :
    [csl| x : (v. v = p ∧ I n) ⊢ while: {test x} do {body x} : UnitAtom H] := by
  induction n with
  | zero =>
    rw [fromInput_while]
    apply Triple.ifAt stop
    exact Triple.retAt p H (fun _ => .unit)
  | succ n ih =>
    rw [fromInput_while]
    apply Triple.ifAt (step n (Nat.lt_succ_self _))
    change Triple _ (fromInput fun x => thenDo (body x) (whileDo (test x) (body x))) _
    rw [fromInput_then]
    exact (run n (Nat.lt_succ_self _)).bind
      (ih (fun i d => step i (Nat.lt_succ_of_lt d)) (fun i d => run i (Nat.lt_succ_of_lt d)))

end
end CSL
