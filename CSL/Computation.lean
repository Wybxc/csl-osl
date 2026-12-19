import CSL.Heap

namespace CSL
noncomputable section

/-- `none` is a fault. Divergence alone is the empty predicate, not `{none}`. -/
def Outcome (B : Type) := Option B → Prop

namespace Outcome
variable {A B : Type}
instance : Monad Outcome where
  pure x := fun z => z = some x
  bind m k := fun z => (z = none ∧ m none) ∨ ∃ x, m (some x) ∧ k x z

@[simp] theorem ret (x : A) (z) : (pure x : Outcome A) z ↔ z = some x := Iff.rfl
theorem bind_mem (m : Outcome A) (k : A → Outcome B) (z) :
    (m >>= k) z ↔ (z = none ∧ m none) ∨ ∃ x, m (some x) ∧ k x z := Iff.rfl
@[simp] theorem normal (m : Outcome A) (k : A → Outcome B) (y) :
    (m >>= k) (some y) ↔ ∃ x, m (some x) ∧ k x (some y) := by simp [bind_mem]
@[simp] theorem fault (m : Outcome A) (k : A → Outcome B) :
    (m >>= k) none ↔ m none ∨ ∃ x, m (some x) ∧ k x none := by simp [bind_mem]

instance : LawfulMonad Outcome := by
  refine LawfulMonad.mk' Outcome ?_ ?_ ?_
  · intro A m
    change (m >>= fun x => pure x) = m
    funext z; cases z <;> simp
  · intro A B x k
    funext z; simp [bind_mem]
  · intro A B C m k l
    funext z; apply propext
    simp only [bind_mem, true_and]
    constructor
    · rintro (⟨rfl, (h | ⟨x, hx, hk⟩)⟩ | ⟨y, (⟨e, _⟩ | ⟨x, hx, hk⟩), hl⟩)
      · exact .inl ⟨rfl, h⟩
      · exact .inr ⟨x, hx, .inl ⟨rfl, hk⟩⟩
      · contradiction
      · exact .inr ⟨x, hx, .inr ⟨y, hk, hl⟩⟩
    · rintro (⟨rfl, h⟩ | ⟨x, hx, (⟨rfl, hk⟩ | ⟨y, hk, hl⟩)⟩)
      · exact .inl ⟨rfl, .inl h⟩
      · exact .inl ⟨rfl, .inr ⟨x, hx, hk⟩⟩
      · exact .inr ⟨y, .inr ⟨x, hx, hk⟩, hl⟩
end Outcome

abbrev Row (Loc : Type) [InfiniteLoc Loc] := Value Loc × Heap Loc
/-- One execution keeps its allocator fixed. The carrier is either a
value with a heap or, for commands, just the heap. -/
abbrev Collect (Loc : Type) [InfiniteLoc Loc] (S : Type := Row Loc) := ReaderT (Allocator Loc) Outcome S
abbrev Comp (Loc : Type) [InfiniteLoc Loc] (S : Type := Row Loc) := S → Collect Loc S
variable {Loc : Type} [InfiniteLoc Loc] {I S : Type}

/-- Inclusion of complete outcomes, including faults, at fixed inputs
and policies. It is also the order used for loop approximations. -/
def Below (c k : Comp Loc S) := ∀ x a z, c x a z → k x a z

theorem Below.refl (c : Comp Loc S) : Below c c := fun _ _ _ => id

def observe (X : Collect Loc S) : Outcome S := fun z => ∃ a, X a z

def extend (c : Comp Loc S) (X : Collect Loc S) : Collect Loc S := X >>= c
def seq (c k : Comp Loc S) : Comp Loc S := fun x => extend k (c x)
infixl:55 " ;; " => CSL.seq

theorem extend_apply (c : Comp Loc S) (X : Collect Loc S) (a : Allocator Loc) :
    extend c X a = (X a >>= fun x => c x a) := rfl
theorem extend_seq (c k : Comp Loc S) (X : Collect Loc S) :
    extend (c ;; k) X = extend k (extend c X) := (bind_assoc ..).symm
theorem seq_assoc (c k l : Comp Loc S) : (c ;; k) ;; l = c ;; (k ;; l) :=
  funext fun x => (extend_seq k l (c x)).symm

theorem Below.seq {f g c k : Comp Loc S} (h : Below f g) (l : Below c k) :
    Below (f ;; c) (g ;; k) := by
  intro x a z u
  apply (Outcome.bind_mem (g x a) (fun y => k y a) z).mpr
  rcases (Outcome.bind_mem (f x a) (fun y => c y a) z).mp u with ⟨e,m⟩|⟨y,p,q⟩
  · exact .inl ⟨e,h x a _ m⟩
  · exact .inr ⟨y,h x a _ p,l y a z q⟩

def bottom : Comp Loc := fun _ _ _ => False
def ret (e : Value Loc → Value Loc) : Comp Loc := fun x => pure (e x.1, x.2)
def constVal (w : Value Loc) : Comp Loc := ret fun _ => w
def choice (c : I → Comp Loc S) : Comp Loc S := fun x a z => ∃ i, c i x a z
def input (k : Value Loc → Comp Loc) : Comp Loc := fun x => k x.1 x
def noArg (c : Comp Loc) := ∀ (v w : Value Loc) h, c (v,h) = c (w,h)

def alloc (w : Value Loc) : Comp Loc := fun x a z =>
  ∃ p, a.offers x.2 p ∧ z = some (Value.loc p, x.2.put p (some w))

/-- All operands are values. An invalid address and a missing cell
both yield the singleton fault outcome. -/
def access (p : Value Loc) (op : Value Loc → Value Loc × Option (Value Loc)) : Comp Loc :=
  fun x _ z =>
    match p with
    | .loc q =>
      match x.2.get q with
      | none => z = none
      | some v => z = some ((op v).1, x.2.put q (op v).2)
    | _ => z = none

def read (p : Value Loc) : Comp Loc := access p fun w => (w, some w)
def write (p w : Value Loc) : Comp Loc := access p fun _ => (Value.unit, some w)
def free (p : Value Loc) : Comp Loc := access p fun _ => (Value.unit, none)

/-- On actual locations this is the location-indexed operation, on all
heaps and for every result, including fault. -/
theorem access_loc (p : Loc) (op : Value Loc → Value Loc × Option (Value Loc)) (v : Value Loc) (h : Heap Loc)
    (a : Allocator Loc) (z) : access (Value.loc p) op (v,h) a z ↔
      match h.get p with
      | none => z = none
      | some w => z = some ((op w).1,h.put p (op w).2) := Iff.rfl

theorem access_invalid {p : Value Loc} (hp : ¬ ∃ q, p = .loc q)
    (op : Value Loc → Value Loc × Option (Value Loc)) (x : Row Loc) (a : Allocator Loc) (z) :
    access p op x a z ↔ z = none := by
  cases p <;> first | exact Iff.rfl | exact False.elim (hp ⟨_,rfl⟩)

theorem access_missing {h : Heap Loc} {p : Loc} (e : h.get p = none)
    (op : Value Loc → Value Loc × Option (Value Loc)) (v : Value Loc) (a : Allocator Loc) (z) :
    access (Value.loc p) op (v,h) a z ↔ z = none := by rw [access_loc,e]

theorem access_hit {h : Heap Loc} {p : Loc} {w : Value Loc} (e : h.get p = some w)
    (op : Value Loc → Value Loc × Option (Value Loc)) (v : Value Loc) (a : Allocator Loc) (z) :
    access (Value.loc p) op (v,h) a z ↔ z = some ((op w).1, h.put p (op w).2) := by
  rw [access_loc,e]

theorem read_hit {h : Heap Loc} {p : Loc} {w : Value Loc} (e : h.get p = some w)
    (v : Value Loc) (a : Allocator Loc) (z) :
    read (Value.loc p) (v,h) a z ↔ z = some (w,h) := by
  simp [read, access_hit e, Heap.put_same e]

/-- Internal closure for the locality proof. Arbitrary value functions here
are semantic tools. Public programs use the stricter HeapLang constructors. -/
inductive Prog : Comp Loc → Prop where
  | bottom : Prog bottom
  | ret (e : Value Loc → Value Loc) : Prog (ret e)
  | alloc (w : Value Loc) : Prog (alloc w)
  | read (p : Value Loc) : Prog (read p)
  | write (p w : Value Loc) : Prog (write p w)
  | free (p : Value Loc) : Prog (free p)
  | seq {c k : Comp Loc} : Prog c → Prog k → Prog (c ;; k)
  | choice {J : Type} [Nonempty J] {c : J → Comp Loc} :
      (∀ j, Prog (c j)) → Prog (choice c)
  | input {k : Value Loc → Comp Loc} : (∀ v, Prog (k v)) → Prog (input k)

theorem Prog.constVal (w : Value Loc) : Prog (constVal w) := .ret _
end
end CSL
