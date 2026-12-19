import CSL.HeapLang

/-! Parsing expands directly to shallow combinators. Identifiers denote
lexical variables. The # syntax injects data and {...} splices an expression.
No user syntax tree survives elaboration. -/
namespace CSL.HeapLang

declare_syntax_cat heapExpr
syntax:max ident : heapExpr
syntax:max "#" ident : heapExpr
syntax:max "#(" term ")" : heapExpr
syntax:max "#()" : heapExpr
syntax:max "#true" : heapExpr
syntax:max "#false" : heapExpr
syntax:max "#" num : heapExpr
syntax:max "{" term "}" : heapExpr
syntax:max "(" heapExpr ")" : heapExpr
syntax:max "(" heapExpr "," heapExpr ")" : heapExpr
scoped syntax:80 "Fst" heapExpr:80 : heapExpr
scoped syntax:80 "Snd" heapExpr:80 : heapExpr
syntax:80 "!" heapExpr:80 : heapExpr
scoped syntax:80 "ref" heapExpr:80 : heapExpr
scoped syntax:80 "Free" heapExpr:80 : heapExpr
syntax:70 heapExpr:70 " * " heapExpr:71 : heapExpr
syntax:65 heapExpr:65 " + " heapExpr:66 : heapExpr
syntax:65 heapExpr:65 " - " heapExpr:66 : heapExpr
syntax:50 heapExpr:51 " = " heapExpr:51 : heapExpr
syntax:50 heapExpr:51 " < " heapExpr:51 : heapExpr
syntax:50 heapExpr:51 " ≤ " heapExpr:51 : heapExpr
syntax:40 heapExpr:41 " <- " heapExpr:40 : heapExpr
syntax:10 heapExpr:11 " ;; " heapExpr:10 : heapExpr
syntax:lead "let: " ident " := " heapExpr " in " heapExpr : heapExpr
syntax:lead "if: " heapExpr " then " heapExpr " else " heapExpr : heapExpr
syntax:lead "while: " heapExpr " do " heapExpr : heapExpr
syntax:max "[heap|" heapExpr "]" : term

macro_rules
  | `([heap| $x:ident]) => `(var $x)
  | `([heap| #$x:ident]) => `(int $x)
  | `([heap| #($v:term)]) => `(int $v)
  | `([heap| #()]) => `(unit)
  | `([heap| #true]) => `(bool true)
  | `([heap| #false]) => `(bool false)
  | `([heap| #$n:num]) => `(int ($n : Int))
  | `([heap| {$e:term}]) => `($e)
  | `([heap| ($e:heapExpr)]) => `([heap| $e])
  | `([heap| ($x:heapExpr, $y:heapExpr)]) => `(pair [heap| $x] [heap| $y])
  | `([heap| Fst $e:heapExpr]) => `(project true [heap| $e])
  | `([heap| Snd $e:heapExpr]) => `(project false [heap| $e])
  | `([heap| !$e:heapExpr]) => `(load [heap| $e])
  | `([heap| ref $e:heapExpr]) => `(CSL.HeapLang.ref [heap| $e])
  | `([heap| Free $e:heapExpr]) => `(release [heap| $e])
  | `([heap| $l:heapExpr * $r:heapExpr]) => `(arith (fun i j => i * j) [heap| $l] [heap| $r])
  | `([heap| $l:heapExpr + $r:heapExpr]) => `(arith (fun i j => i + j) [heap| $l] [heap| $r])
  | `([heap| $l:heapExpr - $r:heapExpr]) => `(arith (fun i j => i - j) [heap| $l] [heap| $r])
  | `([heap| $l:heapExpr = $r:heapExpr]) => `(equal [heap| $l] [heap| $r])
  | `([heap| $l:heapExpr < $r:heapExpr]) => `(cmp (fun i j => decide (i < j)) [heap| $l] [heap| $r])
  | `([heap| $l:heapExpr ≤ $r:heapExpr]) => `(cmp (fun i j => decide (i ≤ j)) [heap| $l] [heap| $r])
  | `([heap| $l:heapExpr <- $r:heapExpr]) => `(store [heap| $l] [heap| $r])
  | `([heap| $a:heapExpr ;; $b:heapExpr]) => `(thenDo [heap| $a] [heap| $b])
  | `([heap| let: $x:ident := $a:heapExpr in $b:heapExpr]) =>
    `(letIn [heap| $a] (fun $x => [heap| $b]))
  | `([heap| if: $test:heapExpr then $yes:heapExpr else $no:heapExpr]) =>
    `(ifThenElse [heap| $test] [heap| $yes] [heap| $no])
  | `([heap| while: $test:heapExpr do $body:heapExpr]) =>
    `(whileDo [heap| $test] [heap| $body])

end CSL.HeapLang
