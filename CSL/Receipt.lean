import CSL.Fiber
import CSL.Primitives

/-! A replaceable submission service may report either decision with an
arbitrary receipt number. A ledger must record the caller's request number,
not the transient receipt number. No implementation is imported here. -/
namespace CSL
noncomputable section
namespace Receipt

structure Word where
  accepted : Bool
  number : Nat
deriving DecidableEq, Repr

private theorem bounded {A : Type} (f : A → Nat) (xs : List A) :
    ∃ n, ∀ x ∈ xs, f x < n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n + f x + 1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := h y hy; omega

instance : Space Word where
  unit := ⟨false,0⟩
  address v := v.accepted = false
  fresh xs := by
    obtain ⟨n,h⟩ := bounded (fun x => x.val.number) xs
    let p : {x : Word // x.accepted = false} := ⟨⟨false,n⟩,rfl⟩
    exact ⟨p,fun e => Nat.lt_irrefl n (h p e)⟩

abbrev Addr := Loc Word
def loc (n : Nat) : Addr := ⟨⟨false,n⟩,rfl⟩
def request (n : Nat) : Word := ⟨false,n⟩
def entry (n : Nat) (b : Bool) : Word := ⟨b,n⟩
/-- The gate and the repeat-query client use one representation of a bit.
Both polling implementations test the same field of Word. -/
def bit (b : Bool) : Word := entry 0 b
def waiting (w : Word) : Bool := !w.accepted

def reports (F : HProp Word) (b : Bool) : Word → HProp Word :=
  fun v h => v.accepted = b ∧ F h
def replies (F : HProp Word) : Ctx Word :=
  Plus (Upper (Atom (reports F true))) (Upper (Atom (reports F false)))

theorem resource_replies (F : HProp Word) :
    Resource F (replies emp) = replies F := by
  unfold replies reports
  rw [resource_plus,resource_empty_post,resource_empty_post]

/-- The two contributions must be live. No enumeration, separation from
the background, or stability of the receipt number is promised. -/
structure Service (k : Comp Word) : Prop where
  program : Prog k
  offer : ∀ n, Triple (AtRow (request n,Heap.emp)) k (replies emp)

def record (j : Addr) (n : Nat) : Comp Word :=
  input fun w => write j.val (entry n w.accepted) ;; read j.val

/-- Save the request number in a meta-language closure before the call.
The result binder of the service cannot refer to the old input. -/
def submit (k : Comp Word) (j : Addr) : Comp Word :=
  input fun v => k ;; record j v.number

def before (j : Addr) (old : Word) (n : Nat) : Row Word :=
  (request n,Heap.cell j old)
def after (j : Addr) (n : Nat) (b : Bool) : Row Word :=
  (entry n b,Heap.cell j (entry n b))
def logged (j : Addr) (n : Nat) : Ctx Word :=
  Atom (fun v h => (v,h) = after j n true ∨ (v,h) = after j n false)

variable {k : Comp Word}

theorem Service.submitProg (h : Service k) (j : Addr) : Prog (submit k j) :=
  .input fun _ => .seq h.program (.input fun _ => .seq (.write _ _) (.read _))

theorem Service.framed (h : Service k) (j : Addr) (old : Word) (n : Nat) :
    Triple (AtRow (before j old n)) k (replies (pt j.val old)) := by
  rw [← resource_replies,pt_loc]
  exact ((h.offer n).frame h.program (· = Heap.cell j old)).strengthen
    (attach_empty (request n) (Heap.cell j old))

theorem record_one (j : Addr) (old : Word) (n : Nat) (b : Bool) :
    Triple (Upper (Atom (reports (pt j.val old) b))) (record j n) (AtRow (after j n b)) := by
  rw [pt_loc]
  apply Triple.only (q := fun v h => (v,h) = after j n b) _ (fun _ e => e)
  apply Triple.rows
  rintro ⟨w,f⟩ ⟨e,g⟩
  change w.accepted = b at e
  change f = Heap.cell j old at g
  subst f; subst b
  unfold record
  apply Triple.dispatch
  have t := (Triple.write j.val old (entry n w.accepted) w).bind (Triple.read j.val _ _)
  rw [atom_cell,atom_cell] at t
  exact t.eachOut rfl

/-- Client proof using only the public service contract. -/
theorem Service.client (h : Service k) (j : Addr) (old : Word) (n : Nat) :
    Triple (AtRow (before j old n)) (submit k j) (logged j n) := by
  unfold submit before
  apply Triple.dispatch
  apply (h.framed j old n).bind
  unfold logged; rw [← plus_rows]
  exact (record_one j old n true).plus (record_one j old n false)

/-- Any heap group can remain in the caller's hands. The observable receipt
number has already been replaced by the saved request number. -/
theorem Service.isolated (h : Service k) (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (AtRow (before j old n)) R) (submit k j) (Sep (logged j n) R) :=
  (h.client j old n).independent (h.submitProg j) (tight_atom _) R

/-- A cover can repeat request numbers and choose different previous
ledger contents. The exact final relation forgets both multiplicities. -/
def requests {I : Type} (j : Addr) (old : I → Word) (n : I → Nat) : Ctx Word :=
  Atom (fun v h => ∃ i, (v,h) = before j (old i) (n i))
def decisions {I : Type} (j : Addr) (n : I → Nat) : Ctx Word :=
  Atom (fun v h => ∃ i, (v,h) = after j (n i) true ∨ (v,h) = after j (n i) false)

theorem Service.batch {I : Type} [Nonempty I] (h : Service k)
    (j : Addr) (old : I → Word) (n : I → Nat) :
    Triple (requests j old n) (submit k j) (decisions j n) := by
  refine (Triple.sumOf (fun i => h.client j (old i) (n i))).consequence ?_ ?_
  · intro r p
    exact ⟨fun i => Group.one (before j (old i) (n i)), Group.ext p,fun _ _ => Iff.rfl⟩
  · rintro _ ⟨s,rfl,e⟩ y
    exact exists_congr fun i => e i y

theorem Service.batch_isolated {I : Type} [Nonempty I] (h : Service k) (j : Addr)
    (old : I → Word) (n : I → Nat) (R : HCtx Word) :
    Triple (Sep (requests j old n) R) (submit k j) (Sep (decisions j n) R) :=
  (h.batch j old n).independent (h.submitProg j) (tight_atom _) R

end Receipt
end
end CSL
