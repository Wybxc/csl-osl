import CSL.Rules

/-! Commands execute on heaps. A successful command has no result slot.
Operands are read on the pre-state. None in an operand means a fault,
never the empty set of outcomes. -/
namespace CSL
noncomputable section

abbrev Cmd (Loc : Type) [InfiniteLoc Loc] := Comp Loc (Heap Loc)

namespace Cmd
open Classical
variable {Loc I : Type} [InfiniteLoc Loc]

abbrev Expr (Loc : Type) [InfiniteLoc Loc] := Heap Loc → Option (Value Loc)

def val (v : Value Loc) : Expr Loc := fun _ => some v

def load (p : Expr Loc) : Expr Loc := fun h => do
  let .loc q ← p h | none
  h.get q

def equal (e f : Expr Loc) : Expr Loc := fun h => do
  let x ← e h
  let y ← f h
  return .bool (decide (x = y))

/-- Only integers can be supplied to the host arithmetic operation. -/
def arith (op : Int → Int → Int) (e f : Expr Loc) : Expr Loc := fun h => do
  let a ← e h
  let b ← f h
  match a,b with
  | .int x,.int y => some (.int (op x y))
  | _,_ => none

def sub (e f : Expr Loc) : Expr Loc := arith (· - ·) e f

/-- A conditional expression evaluates only the selected operand. -/
def select (test yes no : Expr Loc) : Expr Loc := fun h =>
  match test h with
  | some (.bool true) => yes h
  | some (.bool false) => no h
  | _ => none

def less (e f : Expr Loc) : Expr Loc := fun h => do
  let a ← e h
  let b ← f h
  match a,b with
  | .int x,.int y => some (.bool (decide (x < y)))
  | _,_ => none

inductive ReadOnly : Expr Loc → Prop where
  | val (v) : ReadOnly (val v)
  | load {p} : ReadOnly p → ReadOnly (load p)
  | equal {e f} : ReadOnly e → ReadOnly f → ReadOnly (equal e f)
  | arith (op) {e f} : ReadOnly e → ReadOnly f → ReadOnly (arith op e f)
  | select {t e f} : ReadOnly t → ReadOnly e → ReadOnly f → ReadOnly (select t e f)
  | less {e f} : ReadOnly e → ReadOnly f → ReadOnly (less e f)

theorem ReadOnly.sub {e f : Expr Loc} (he : ReadOnly e) (hf : ReadOnly f) :
    ReadOnly (sub e f) := .arith _ he hf

def skip : Cmd Loc := fun h => pure h
def diverge : Cmd Loc := fun _ _ _ => False

/-- Reading the pointer is not enough. The pointed-to slot must exist. -/
def slot (p : Expr Loc) (h : Heap Loc) : Option Loc := do
  let .loc q ← p h | none
  let _ ← h.get q
  return q

def store (p e : Expr Loc) : Cmd Loc := fun h _ z =>
  z = (do
    let v ← e h
    let q ← slot p h
    return h.put q (some v))

def free (p : Expr Loc) : Cmd Loc := fun h _ z =>
  z = (slot p h).map (fun q => h.put q none)

/-- Validate the output slot before allocation. Its old content is
overwritten, with no implicit disposal of a previous pointee. -/
def alloc (p e : Expr Loc) : Cmd Loc := fun h a z =>
  match e h, slot p h with
  | some v, some q =>
    ∃ b, a.offers h b ∧ z = some ((h.put b (some v)).put q (some (.loc b)))
  | _, _ => z = none

def branch (e : Expr Loc) (yes no : Cmd Loc) : Cmd Loc := fun h =>
  match e h with
  | some (.bool true) => yes h
  | some (.bool false) => no h
  | _ => fun _ z => z = none

def approx (e : Expr Loc) (body : Cmd Loc) : Nat → Cmd Loc
  | 0 => diverge
  | n+1 => branch e (body ;; approx e body n) skip

def loop (e : Expr Loc) (body : Cmd Loc) : Cmd Loc := choice (approx e body)

/-- Raw construction for the locality proof. Arbitrary literal families
are allowed here. Use Cmd.Source for the public address interface. -/
inductive Program : Cmd Loc → Prop where
  | skip : Program skip
  | diverge : Program diverge
  | store {p e} : ReadOnly p → ReadOnly e → Program (store p e)
  | free {p} : ReadOnly p → Program (free p)
  | alloc {p e} : ReadOnly p → ReadOnly e → Program (alloc p e)
  | seq {c k} : Program c → Program k → Program (c ;; k)
  | choice {J : Type} [Nonempty J] {c : J → Cmd Loc} :
      (∀ j, Program (c j)) → Program (choice c)
  | branch {e c k} : ReadOnly e → Program c → Program k → Program (branch e c k)
  | loop {e c} : ReadOnly e → Program c → Program (loop e c)

theorem Program.either {c k : Cmd Loc} (h : Program c) (u : Program k) :
    Program (either c k) := by
  apply Program.choice
  intro i
  cases i <;> assumption

/-- Ordinary heap assertions are lifted exactly to nonempty heap groups. -/
def Atom (F : HProp Loc) : HCtx Loc := fun r => ∀ h, r.has h ↔ F h

end Cmd
end
end CSL
