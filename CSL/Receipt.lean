import CSL.Fiber
import CSL.HeapSyntax

/-! A replaceable submission service may report either decision with an
arbitrary receipt number. A ledger must record the caller's request number,
not the transient receipt number. No implementation is imported here. -/
namespace CSL
noncomputable section
namespace Receipt

open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

def request (n : Nat) : Value Loc := .int n
def entry (n : Nat) (b : Bool) : Value Loc := .pair (.int n) (.bool b)

def reports (F : HProp Loc) (b : Bool) : Value Loc → HProp Loc :=
  fun v h => (∃ n, v = entry n b) ∧ F h
def replies (F : HProp Loc) : Ctx Loc :=
  Plus (Upper (Atom (reports F true))) (Upper (Atom (reports F false)))

theorem resource_replies (F : HProp Loc) :
    Resource F (replies emp) = replies F := by
  unfold replies reports
  rw [resource_plus,resource_empty_post,resource_empty_post]

/-- The two contributions must be live. No enumeration, separation from
the background, or stability of the receipt number is promised. -/
structure Service (k : Comp Loc) : Prop where
  program : Prog k
  offer : ∀ n, Triple (AtRow (request n,Heap.emp)) k (replies emp)

def record (j : Loc) (v : Value Loc) : Comp Loc := input fun w =>
  (Raw.letIn (Raw.store (Raw.val (.loc j))
    (Raw.binary Value.pair (Raw.val v) (Raw.project false (Raw.val w)))) fun _ =>
      Raw.load (Raw.val (.loc j))).run

def submit (k : Comp Loc) (j : Loc) : Comp Loc :=
  input fun v => k ;; record j v

/-- The library receives exactly the request. Only the caller captures
the ledger and the original request across the call. -/
def client (k : Var → Expr Loc) (j : Loc) : Comp Loc :=
  withParam (fun p x =>
    [heap| let: out := {invoke k (var x)} in p <- (x,Snd out) ;; !p]) (.loc j)

theorem client_eq (k : Var → Expr Loc) (j : Loc) :
    client k j = submit (fromInput k) j := by
  funext x
  obtain ⟨v,h⟩ := x
  change ((Raw.call (fromInput k) (fromInput_prog k) (Raw.val v)).run ;;
    record j v) (v,h) = (fromInput k ;; record j v) (v,h)
  rw [Raw.call_val]; rfl

def before (j : Loc) (old : Value Loc) (n : Nat) : Row Loc :=
  (request n,Heap.cell j old)
def after (j : Loc) (n : Nat) (b : Bool) : Row Loc :=
  (entry n b,Heap.cell j (entry n b))
def logged (j : Loc) (n : Nat) : Ctx Loc :=
  Atom (fun v h => (v,h) = after j n true ∨ (v,h) = after j n false)

variable {k : Comp Loc}

theorem Service.submitProg (h : Service k) (j : Loc) : Prog (submit k j) :=
  .input fun _ => .seq h.program (.input fun _ => Raw.Expr.program _)

private theorem framed_offer {n : Nat} (prog : Prog k)
    (offer : Triple (AtRow (request n,Heap.emp)) k (replies emp)) (j : Loc) (old : Value Loc) :
    Triple (AtRow (before j old n)) k (replies (pt (Value.loc j) old)) := by
  rw [← resource_replies,pt_loc]
  exact (offer.frame prog (· = Heap.cell j old)).strengthen
    (attach_empty (request n) (Heap.cell j old))

theorem Service.framed (h : Service k) (j : Loc) (old : Value Loc) (n : Nat) :
    Triple (AtRow (before j old n)) k (replies (pt (Value.loc j) old)) :=
  framed_offer h.program (h.offer n) j old

theorem record_one (j : Loc) (old : Value Loc) (n : Nat) (b : Bool) :
    Triple (Upper (Atom (reports (pt (Value.loc j) old) b))) (record j (request n)) (AtRow (after j n b)) := by
  rw [pt_loc]
  apply Triple.only (q := fun v h => (v,h) = after j n b) _ (fun _ e => e)
  apply Triple.rows
  rintro ⟨w,f⟩ ⟨e,g⟩
  change ∃ m, w = entry m b at e
  obtain ⟨m,rfl⟩ := e
  change f = Heap.cell j old at g
  subst f
  unfold record
  apply Triple.dispatch
  simp only [entry,Raw.project_pair,Bool.false_eq_true,↓reduceIte,Raw.binary_val,
    Raw.seq_run,Raw.store_val,Raw.load_val]
  have t := (Triple.write (.loc j) old (entry n b) (entry m b)).bind (Triple.read (.loc j) _ _)
  rw [atom_cell,atom_cell] at t
  exact t.eachOut rfl

/-- A client for a fixed request needs the offer only at that request. -/
theorem client_at {n : Nat} (prog : Prog k)
    (offer : Triple (AtRow (request n,Heap.emp)) k (replies emp)) (j : Loc) (old : Value Loc) :
    Triple (AtRow (before j old n)) (submit k j) (logged j n) := by
  unfold submit before
  apply Triple.dispatch
  apply (framed_offer prog offer j old).bind
  unfold logged; rw [← plus_rows]
  exact (record_one j old n true).plus (record_one j old n false)

/-- Client proof using only the public service contract. -/
theorem Service.client (h : Service k) (j : Loc) (old : Value Loc) (n : Nat) :
    Triple (AtRow (before j old n)) (submit k j) (logged j n) :=
  client_at h.program (h.offer n) j old

/-- Any heap group can remain in the caller's hands. The observable receipt
number has already been replaced by the saved request number. -/
theorem Service.isolated (h : Service k) (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R) (submit k j) (Sep (logged j n) R) :=
  (h.client j old n).independent (h.submitProg j) (tight_atom _) R

/-- A cover can repeat request numbers and choose different previous
ledger contents. The exact final relation forgets both multiplicities. -/
def requests {I : Type} (j : Loc) (old : I → Value Loc) (n : I → Nat) : Ctx Loc :=
  Atom (fun v h => ∃ i, (v,h) = before j (old i) (n i))
def decisions {I : Type} (j : Loc) (n : I → Nat) : Ctx Loc :=
  Atom (fun v h => ∃ i, (v,h) = after j (n i) true ∨ (v,h) = after j (n i) false)

theorem Service.batch {I : Type} [Nonempty I] (h : Service k)
    (j : Loc) (old : I → Value Loc) (n : I → Nat) :
    Triple (requests j old n) (submit k j) (decisions j n) := by
  refine (Triple.sumOf (fun i => h.client j (old i) (n i))).consequence ?_ ?_
  · intro r p
    exact ⟨fun i => Group.one (before j (old i) (n i)), Group.ext p,fun _ _ => Iff.rfl⟩
  · rintro _ ⟨s,rfl,e⟩ y
    exact exists_congr fun i => e i y

theorem Service.batch_isolated {I : Type} [Nonempty I] (h : Service k) (j : Loc)
    (old : I → Value Loc) (n : I → Nat) (R : HCtx Loc) :
    Triple (Sep (requests j old n) R) (submit k j) (Sep (decisions j n) R) :=
  (h.batch j old n).independent (h.submitProg j) (tight_atom _) R

end Receipt
end
end CSL
