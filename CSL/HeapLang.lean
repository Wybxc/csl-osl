import CSL.HeapRules

/-! Public first-order expressions. Each HOAS binder supplies a symbolic
variable, never a runtime value. The levels below index a lexical environment
in the denotation. There is no syntax tree, interpreter or term substitution.

Generated is a construction proof for families of denotations. The more
general CSL.Prog suffices for locality, but is deliberately insufficient for
admission through this interface. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc]

/-- A lexical binder is a symbolic name. Inspecting even its numeric level
would reveal only static nesting, never a heap location. -/
structure Var where
  private mk ::
  private level : Nat

/-- Slot assignment is internal to interpreting a lexical binding. -/
def bindAt (i : Nat) (e k : (Nat → Value Loc) → Raw.Expr Loc) (ρ : Nat → Value Loc) : Raw.Expr Loc :=
  Raw.letIn (e ρ) fun w => k (fun j => if j = i then w else ρ j)

/-- No operation here accepts a host function on runtime values.
In particular, arithmetic consumes only successfully decoded integers. -/
inductive Generated : ((Nat → Value Loc) → Raw.Expr Loc) → Prop where
  | var (i : Nat) : Generated (fun ρ => Raw.val (ρ i))
  | unit : Generated (fun _ => Raw.val Value.unit)
  | int (i : Int) : Generated (fun _ => Raw.val (.int i))
  | bool (b : Bool) : Generated (fun _ => Raw.val (.bool b))
  | diverge : Generated (fun _ => Raw.diverge)
  | fault : Generated (fun _ => Raw.fault)
  | letIn {e k} (i : Nat) : Generated e → Generated k → Generated (bindAt i e k)
  | invoke {e body} : Generated e → Generated body →
      Generated (fun ρ => Raw.letIn (e ρ) fun v => body (fun _ => v))
  | thenDo {e f} : Generated e → Generated f →
      Generated (fun ρ => Raw.letIn (e ρ) fun _ => f ρ)
  | choices {J : Type} [Nonempty J] {es : J → _} : (∀ i, Generated (es i)) →
      Generated (fun ρ => Raw.choices fun i => es i ρ)
  | pair {e f} : Generated e → Generated f →
      Generated (fun ρ => Raw.binary Value.pair (e ρ) (f ρ))
  | project (b : Bool) {e} : Generated e → Generated (fun ρ => Raw.project b (e ρ))
  | ref {e} : Generated e → Generated (fun ρ => Raw.ref (e ρ))
  | load {e} : Generated e → Generated (fun ρ => Raw.load (e ρ))
  | store {p e} : Generated p → Generated e → Generated (fun ρ => Raw.store (p ρ) (e ρ))
  | release {e} : Generated e → Generated (fun ρ => Raw.release (e ρ))
  | equal {e f} : Generated e → Generated f →
      Generated (fun ρ => Raw.equal (e ρ) (f ρ))
  | arith (op : Int → Int → Int) {e f} : Generated e → Generated f →
      Generated (fun ρ => Raw.intOp (fun i j => .int (op i j)) (e ρ) (f ρ))
  | cmp (op : Int → Int → Bool) {e f} : Generated e → Generated f →
      Generated (fun ρ => Raw.intOp (fun i j => .bool (op i j)) (e ρ) (f ρ))
  | ite {t e f} : Generated t → Generated e → Generated f →
      Generated (fun ρ => Raw.ifThenElse (t ρ) (e ρ) (f ρ))
  | loop {t e} : Generated t → Generated e →
      Generated (fun ρ => Raw.whileDo (t ρ) (e ρ))

structure Expr (Loc : Type) [InfiniteLoc Loc] where
  private mk ::
  eval : Nat → (Nat → Value Loc) → Raw.Expr Loc
  generated : ∀ n, Generated (eval n)

def Expr.run (e : Expr Loc) : Comp Loc := (e.eval 0 (fun _ => Value.unit)).run
instance : CoeFun (Expr Loc) (fun _ => Comp Loc) := ⟨Expr.run⟩

theorem Expr.program (e : Expr Loc) : Prog e.run :=
  (e.eval 0 (fun _ => Value.unit)).program

theorem Expr.closed (e : Expr Loc) : noArg e.run :=
  (e.eval 0 (fun _ => Value.unit)).closed

/-- Bind the explicit argument of a first-order program. Only the
denotation has access to its actual value. -/
def fromInput (k : Var → Expr Loc) : Comp Loc :=
  input fun v => ((k ⟨0⟩).eval 1 (fun _ => v)).run

theorem fromInput_prog (k : Var → Expr Loc) : Prog (fromInput k) :=
  .input fun v => ((k ⟨0⟩).eval 1 (fun _ => v)).program

/-- An explicit external argument, for example the caller's ledger
pointer, in addition to the input row. Both binders are symbolic.
Neither variable is the result of an implicit preceding computation. -/
def withParam (k : Var → Var → Expr Loc) (p : Value Loc) : Comp Loc :=
  input fun v => ((k ⟨0⟩ ⟨1⟩).eval 2 (fun i => if i = 0 then p else v)).run

theorem withParam_prog (k : Var → Var → Expr Loc) (p : Value Loc) : Prog (withParam k p) :=
  .input fun v => ((k ⟨0⟩ ⟨1⟩).eval 2 (fun i => if i = 0 then p else v)).program

def var (x : Var) : Expr Loc := ⟨fun _ ρ => Raw.val (ρ x.level),fun _ => .var _⟩
def unit : Expr Loc := ⟨fun _ _ => Raw.val Value.unit,fun _ => .unit⟩
def int (i : Int) : Expr Loc := ⟨fun _ _ => Raw.val (.int i),fun _ => .int i⟩
def bool (b : Bool) : Expr Loc := ⟨fun _ _ => Raw.val (.bool b),fun _ => .bool b⟩
def diverge : Expr Loc := ⟨fun _ _ => Raw.diverge,fun _ => .diverge⟩
def fault : Expr Loc := ⟨fun _ _ => Raw.fault,fun _ => .fault⟩

def letIn (e : Expr Loc) (k : Var → Expr Loc) : Expr Loc where
  eval n := bindAt n (e.eval n) ((k ⟨n⟩).eval (n+1))
  generated n := .letIn n (e.generated n) ((k ⟨n⟩).generated (n+1))

/-- Call a separately defined unary library with an explicit argument.
The library starts in its own lexical scope, exactly as in fromInput.
Use letIn for a continuation that captures the caller's variables. -/
def invoke (lib : Var → Expr Loc) (arg : Expr Loc) : Expr Loc where
  eval n ρ := Raw.letIn (arg.eval n ρ) fun v => (lib ⟨0⟩).eval 1 (fun _ => v)
  generated n := .invoke (arg.generated n) ((lib ⟨0⟩).generated 1)

theorem invoke_run (lib : Var → Expr Loc) (arg : Expr Loc) :
    (invoke lib arg).run = arg.run ;; fromInput lib := rfl

/-- Sequencing discards the result without introducing a lexical slot. -/
def thenDo (e f : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.letIn (e.eval n ρ) fun _ => f.eval n ρ,
    fun n => .thenDo (e.generated n) (f.generated n)⟩

def choices [Nonempty I] (es : I → Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.choices fun i => (es i).eval n ρ,
    fun n => .choices (es := fun i => (es i).eval n) fun i => (es i).generated n⟩

def choose (e f : Expr Loc) : Expr Loc := choices fun b : Bool => cond b e f

def pair (e f : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.binary Value.pair (e.eval n ρ) (f.eval n ρ),
    fun n => .pair (e.generated n) (f.generated n)⟩
def project (first : Bool) (e : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.project first (e.eval n ρ),fun n => .project _ (e.generated n)⟩

def ref (e : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.ref (e.eval n ρ),fun n => .ref (e.generated n)⟩
def load (e : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.load (e.eval n ρ),fun n => .load (e.generated n)⟩
def store (p e : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.store (p.eval n ρ) (e.eval n ρ),fun n => .store (p.generated n) (e.generated n)⟩
def release (e : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.release (e.eval n ρ),fun n => .release (e.generated n)⟩
def equal (e f : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.equal (e.eval n ρ) (f.eval n ρ),fun n => .equal (e.generated n) (f.generated n)⟩
def arith (op : Int → Int → Int) (e f : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.intOp (fun i j => .int (op i j)) (e.eval n ρ) (f.eval n ρ),
    fun n => .arith op (e.generated n) (f.generated n)⟩
def cmp (op : Int → Int → Bool) (e f : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.intOp (fun i j => .bool (op i j)) (e.eval n ρ) (f.eval n ρ),
    fun n => .cmp op (e.generated n) (f.generated n)⟩
def ifThenElse (test yes no : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.ifThenElse (test.eval n ρ) (yes.eval n ρ) (no.eval n ρ),
    fun n => .ite (test.generated n) (yes.generated n) (no.generated n)⟩
def whileDo (test body : Expr Loc) : Expr Loc :=
  ⟨fun n ρ => Raw.whileDo (test.eval n ρ) (body.eval n ρ),
    fun n => .loop (test.generated n) (body.generated n)⟩

theorem thenDo_run (e f : Expr Loc) : (thenDo e f).run = e.run ;; f.run := rfl

/-- A sequence reuses the lexical argument even when the first expression
returns a different value. The intermediate return of x is a proof cut. -/
theorem fromInput_then (k e : Var → Expr Loc) :
    fromInput (fun x => thenDo (k x) (e x)) =
      fromInput (fun x => thenDo (k x) (var x)) ;; fromInput e := by
  funext ⟨w,f⟩
  let first := (k ⟨0⟩).eval 1 (fun _ => w)
  let body := (e ⟨0⟩).eval 1 (fun _ => w)
  have saved : constVal w ;; fromInput e = body.run := by
    funext x
    change (pure (w,x.2) >>= fromInput e) = _
    rw [pure_bind]
    exact body.closed w x.1 x.2
  change (first.run ;; body.run) (w,f) =
    (first.run ;; constVal w ;; fromInput e) (w,f)
  rw [seq_assoc,saved]

theorem choose_run (e f : Expr Loc) : (choose e f).run = either e.run f.run := by
  unfold choose either
  apply congrArg choice
  funext b; cases b <;> rfl

theorem while_eq (t e : Expr Loc) :
    (whileDo t e).run = (ifThenElse t (thenDo e (whileDo t e)) unit).run :=
  Raw.while_unfold _ _

end
end CSL.HeapLang
