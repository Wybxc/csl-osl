import CSL.HeapSyntax

/-! Expression judgments expand to the existing CSL triple. The input
binder scopes over the program only. In the pair pattern there is still
one input value, with the usual fault on a failed projection. -/
namespace CSL.HeapLang

scoped syntax:max "[csl|" term " ⊢ " heapExpr " : " term "]" : term
scoped syntax:max "[csl|" ident " : " term " ⊢ " heapExpr " : " term "]" : term
scoped syntax:max "[csl|" "(" ident "," ident ")" " : " term " ⊢ " heapExpr " : " term "]" : term

macro_rules
  | `([csl| $P:term ⊢ $e:heapExpr : $Q:term]) =>
    `(Triple $P (Expr.run [heap| $e]) $Q)
  | `([csl| $x:ident : $P:term ⊢ $e:heapExpr : $Q:term]) =>
    `(Triple $P (fromInput fun $x => [heap| $e]) $Q)
  | `([csl| ($x:ident,$y:ident) : $P:term ⊢ $e:heapExpr : $Q:term]) => do
    if x.getId == y.getId then
      Lean.Macro.throwErrorAt y "the two names in an input pair must be distinct"
    `(Triple $P (fromInput fun z => [heap| let: $x := Fst z in let: $y := Snd z in $e]) $Q)

/- A small grammar within the atom only. In particular it does not
redefine Lean's function arrow or conjunction in ordinary terms. -/
declare_syntax_cat cslHeap
syntax:max term:36 : cslHeap
syntax:55 term:56 " ↦ " term:56 : cslHeap
syntax:35 term:36 " ∧ " cslHeap:35 : cslHeap
syntax:lead (priority := high) "∃ " ident ", " cslHeap : cslHeap

private partial def expandHeap (f : Lean.TSyntax `cslHeap) : Lean.MacroM Lean.Term := do
  match f with
  | `(cslHeap| ∃ $x:ident, $g:cslHeap) => `(fun h => Exists fun $x => $(← expandHeap g) h)
  | `(cslHeap| $p:term ∧ $g:cslHeap) => `(fun h => $p ∧ $(← expandHeap g) h)
  | `(cslHeap| $p:term ↦ $w:term) => `(pt $p $w)
  | `(cslHeap| $p:term) =>
    match p with
    | `($x = $y) => `(fun _ => $x = $y)
    | _ => pure p
  | _ => Lean.Macro.throwErrorAt f "expected a heap predicate"

scoped syntax:max "(" ident noWs "." ws cslHeap ")" : term
scoped syntax:max "(" "_" noWs "." ws cslHeap ")" : term
macro_rules
  | `(($v:ident. $f:cslHeap)) => do `(Atom fun $v => $(← expandHeap f))
  | `((_. $f:cslHeap)) => do `(Atom fun _ => $(← expandHeap f))

noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- Passing the original input alongside the result is an ordinary
pair expression. The right operand runs once before the pure variable. -/
theorem fromInput_pair (e : Var → Expr Loc) :
    fromInput (fun x => pair (var x) (e x)) =
      input (fun v => fromInput e ;; ret (Value.pair v)) := by
  funext x
  unfold fromInput pair input var
  dsimp only
  simp only [Raw.binary,Raw.let_val,Raw.let_run]
  rfl

/-- The only equation needed to replace a lexical use with a
separately scoped call is its behavior on actual pairs. -/
theorem Raw.let_as_pair (v : Value Loc) (e : Raw.Expr Loc) (k : Value Loc → Raw.Expr Loc)
    (g : Comp Loc) (acts : ∀ y h, g (.pair v y,h) = (k y).run (y,h)) :
    (Raw.letIn e k).run = (e.run ;; ret (Value.pair v)) ;; g := by
  rw [Raw.let_run,seq_assoc]
  congr 1
  funext ⟨y,h⟩
  change (k y).run (y,h) = (pure (Value.pair v y,h) >>= g)
  rw [pure_bind,acts]

end
end CSL.HeapLang

namespace CSL
open HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {A B C : Ctx Loc}

/-- Use the original input and the result at this one cut. The expression
need not construct a pair in the source. Lean checks the change of scope
on the concrete body. An arbitrary host callback cannot assume it. -/
theorem Triple.bindPair {e : Var → Expr Loc} {k : Var → Var → Expr Loc}
    (t : [csl| x : A ⊢ (x,{e x}) : B])
    (u : [csl| (x,y) : B ⊢ {k x y} : C])
    (scope : fromInput (fun x => letIn (e x) (k x)) =
      fromInput (fun x => pair (var x) (e x)) ;;
      fromInput (fun z => [heap| let: x := Fst z in let: y := Snd z in {k x y}]) := by
      rw [fromInput_pair]
      funext x
      unfold fromInput letIn input seq
      dsimp only [bindAt]
      apply congrFun (Raw.let_as_pair _ _ _ _ ?_) x
      intro y h
      simp only [project,var,Raw.project_pair,Raw.let_val,ite_true,Bool.false_eq_true,ite_false,
        Nat.zero_ne_one]
      exact Raw.Expr.closed _ _ _ _) :
    [csl| x : A ⊢ let: y := {e x} in {k x y} : C] := by
  rw [scope]
  exact t.bind u

end
end CSL
