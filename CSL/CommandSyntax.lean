import CSL.Command

/-! The names in a command are fixed Value parameters. Dynamic addresses
and other data can be obtained by dereferencing expressions. -/
namespace CSL.Cmd

declare_syntax_cat operand
syntax:max ident : operand
syntax:max num : operand
syntax:max "#(" term ")" : operand
syntax:max "#true" : operand
syntax:max "#false" : operand
syntax:max "#()" : operand
syntax:max "(" operand ")" : operand
syntax:80 "*" operand:80 : operand
syntax:70 operand:70 " * " operand:71 : operand
syntax:65 operand:65 " + " operand:66 : operand
syntax:lead "if: " operand " then " operand " else " operand : operand
syntax:65 operand:65 " - " operand:66 : operand
syntax:50 operand:51 " == " operand:51 : operand
syntax:50 operand:51 " < " operand:51 : operand

declare_syntax_cat statement
syntax:max "(" statement ")" : statement
syntax:max "{" term "}" : statement
scoped syntax:max "skip" : statement
syntax:50 "*" operand:51 " := " operand:0 : statement
scoped syntax:50 "*" operand:51 " := " "alloc(" operand ")" : statement
scoped syntax:50 "free(" operand ")" : statement
scoped syntax:max "choose(" statement "," statement ")" : statement
syntax:10 statement:11 " ;; " statement:10 : statement
syntax:lead "if: " operand " then " statement " else " statement : statement
syntax:lead "while: " operand " do " statement : statement

scoped syntax:max "[operand|" operand "]" : term
scoped syntax:max "[cmd|" statement "]" : term

macro_rules
  | `([operand| $v:ident]) => `(val $v)
  | `([operand| $i:num]) => `(val (Value.int $i))
  | `([operand| #($t:term)]) => `(val $t)
  | `([operand| #true]) => `(val (Value.bool true))
  | `([operand| #false]) => `(val (Value.bool false))
  | `([operand| #()]) => `(val Value.unit)
  | `([operand| ($e:operand)]) => `([operand| $e])
  | `([operand| *$e:operand]) => `(load [operand| $e])
  | `([operand| $e:operand * $f:operand]) => `(arith (· * ·) [operand| $e] [operand| $f])
  | `([operand| $e:operand + $f:operand]) => `(arith (· + ·) [operand| $e] [operand| $f])
  | `([operand| if: $t:operand then $e:operand else $f:operand]) =>
    `(select [operand| $t] [operand| $e] [operand| $f])
  | `([operand| $e:operand - $f:operand]) => `(sub [operand| $e] [operand| $f])
  | `([operand| $e:operand == $f:operand]) => `(equal [operand| $e] [operand| $f])
  | `([operand| $e:operand < $f:operand]) => `(less [operand| $e] [operand| $f])
  | `([cmd| ($s:statement)]) => `([cmd| $s])
  | `([cmd| {$c:term}]) => pure c
  | `([cmd| skip]) => `(Cmd.skip)
  | `([cmd| *$p:operand := $e:operand]) => `(store [operand| $p] [operand| $e])
  | `([cmd| *$p:operand := alloc($e:operand)]) => `(Cmd.alloc [operand| $p] [operand| $e])
  | `([cmd| free($p:operand)]) => `(Cmd.free [operand| $p])
  | `([cmd| choose($c:statement,$k:statement)]) => `(either [cmd| $c] [cmd| $k])
  | `([cmd| $c:statement ;; $k:statement]) => `(CSL.seq [cmd| $c] [cmd| $k])
  | `([cmd| if: $e:operand then $c:statement else $k:statement]) =>
    `(Cmd.branch [operand| $e] [cmd| $c] [cmd| $k])
  | `([cmd| while: $e:operand do $c:statement]) => `(Cmd.loop [operand| $e] [cmd| $c])

end CSL.Cmd
