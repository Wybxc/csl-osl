import CSL.Loop
import CSL.Primitives

/-! Internal denotations used by the shallow frontend. An arbitrary
operation here has no status as a public HeapLang expression. -/
namespace CSL.HeapLang
noncomputable section

variable {Loc I : Type} [InfiniteLoc Loc]

namespace Raw

/-- A denotation packaged with proofs. The constructor is private.
Open expressions are ordinary Lean functions into this type. -/
structure Expr (Loc : Type) [InfiniteLoc Loc] where
  private mk ::
  run : Comp Loc
  program : Prog run
  closed : noArg run

instance : CoeFun (Expr Loc) (fun _ => Comp Loc) := ⟨Expr.run⟩

def val (v : Value Loc) : Expr Loc := ⟨constVal v,.constVal v,fun _ _ _ => rfl⟩

def diverge : Expr Loc := ⟨bottom,.bottom,fun _ _ _ => rfl⟩

/-- Unit is disjoint from every location. The existing invalid-read
denotation gives exactly the singleton fault on every heap. -/
def fault : Expr Loc := ⟨read .unit,.read _,fun _ _ _ => rfl⟩

/-- The only argument handed to an external generated program is the
result of its explicit argument expression. -/
def call (k : Comp Loc) (hk : Prog k) (arg : Expr Loc) : Expr Loc where
  run := arg.run ;; k
  program := .seq arg.program hk
  closed := by
    intro u v h
    simp only [seq,arg.closed u v h]

def letIn (e : Expr Loc) (k : Value Loc → Expr Loc) : Expr Loc :=
  call (input fun v => (k v).run) (.input fun v => (k v).program) e

def ref (e : Expr Loc) : Expr Loc := call (input alloc) (.input Prog.alloc) e
def load (e : Expr Loc) : Expr Loc := call (input read) (.input Prog.read) e
def release (e : Expr Loc) : Expr Loc := call (input CSL.free) (.input Prog.free) e

/-- Evaluate the right operand completely before the address expression. -/
def store (p e : Expr Loc) : Expr Loc :=
  letIn e fun w => call (input fun q => write q w) (.input fun q => .write q w) p

def binary (f : Value Loc → Value Loc → Value Loc) (l r : Expr Loc) : Expr Loc :=
  letIn r fun v => letIn l fun u => val (f u v)

open Classical in
def equal (l r : Expr Loc) : Expr Loc :=
  binary (fun u v => .bool (decide (u = v))) l r

def project (first : Bool) (e : Expr Loc) : Expr Loc :=
  letIn e fun v =>
    match v with
    | .pair x y => val (if first then x else y)
    | _ => fault

/-- Both operands evaluate before the type check. -/
def intOp (op : Int → Int → Value Loc) (l r : Expr Loc) : Expr Loc :=
  letIn r fun v => letIn l fun u =>
    match u,v with
    | .int i, .int j => val (op i j)
    | _, _ => fault

/-- Ordinary nonempty choice, independent of the policy. -/
def choices [Nonempty I] (es : I → Expr Loc) : Expr Loc where
  run := choice fun i => (es i).run
  program := .choice fun i => (es i).program
  closed := by
    intro u v h
    funext a z
    exact propext (exists_congr fun i => by dsimp only; rw [(es i).closed u v h])

section Control
def isTrue : Value Loc → Bool
  | .bool b => b
  | _ => false

/-- Used after rejecting true. A non-Boolean faults. -/
def onFalse (e : Comp Loc) : Comp Loc :=
  input fun v => match v with
    | .bool false => e
    | _ => fault.run

theorem onFalse_prog {e : Comp Loc} (h : Prog e) : Prog (onFalse e) := by
  apply Prog.input
  intro v; split
  · exact h
  · exact fault.program

def ifThenElse (test yes no : Expr Loc) : Expr Loc :=
  call (branch isTrue yes.run (onFalse no.run))
    (.branch _ yes.program (onFalse_prog no.program)) test

/-- Evaluate the test once initially and again after each completed body.
The exit check rejects non-Booleans, and the false case returns unit. -/
def whileDo (test body : Expr Loc) : Expr Loc :=
  call (loop isTrue (body.run ;; test.run) ;; onFalse (constVal Value.unit))
    (.seq ((Prog.seq body.program test.program).loop isTrue) (onFalse_prog (.constVal _))) test

end Control
end Raw
end
end CSL.HeapLang
