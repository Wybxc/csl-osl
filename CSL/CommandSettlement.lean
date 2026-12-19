import CSL.CommandFiber
import CSL.CommandFootprint
import CSL.CommandMatch
import CSL.CommandRead
import CSL.CommandSource

/-! A two-port library prepares a temporary payment record. The caller
has an approval bit and owns the ledger only on approval. A declined
request can have no ledger at all. The ledger address can then be
available for allocation. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Cmd Loc}
  (p a q r : Value Loc) (n k : Int)

/-- The request and an empty handle slot. -/
def request (p a : Value Loc) (n : Int) : HProp Loc :=
  hsep (pt p .unit) (pt a (.int n))

/-- The service must return the original amount and one owned copy.
It need not specify or synchronize the addresses of the copies. -/
def ticket (p a : Value Loc) (n : Int) : HProp Loc := fun h =>
  ∃ v, hsep (pt p v) (hsep (pt v (.int n)) (pt a (.int n))) h

def decision (q r : Value Loc) (k : Int) (b : Bool) : HProp Loc :=
  hsep (pt q (.bool b)) (if b then pt r (.int k) else emp)

def settle (p q r : Value Loc) (c : Cmd Loc) : Cmd Loc := [cmd|
  ({c} ;; (if: *q then *r := *r + **p else skip)) ;;
  free(*p) ;; *p := #()]

/-- The library can initialize a fresh cell directly from the request. -/
theorem direct :
    Triple (Atom (request p a n)) [cmd| *p := alloc(*a)] (Upper (Atom (ticket p a n))) := by
  apply (allocate p .unit (.int n) (pt a (.int n)) ?_).strengthen
  · exact fun r m => ⟨r,Group.incl_refl r,m⟩
  · intro h m
    rw [hsep_comm] at m
    exact load_cell m

/-- A staged library first fills the caller's slot. Allocation sees
a different heap, even though both services meet the same contract. -/
theorem staged :
    Triple (Atom (request p a n)) [cmd| *p := *a ;; *p := alloc(*p)]
      (Upper (Atom (ticket p a n))) := by
  refine (assign (pt a (.int n)) p .unit (.int n) (e := load (val a)) ?_).bind ?_
  · intro h m
    rw [hsep_comm] at m
    exact load_cell m
  · exact (allocate p (.int n) (.int n) (pt a (.int n)) (e := load (val p))
      (fun _ m => load_cell m)).strengthen (fun r m => ⟨r,Group.incl_refl r,m⟩)

private theorem ticket_value {h : Heap Loc} (m : ticket p a n h) :
    load (load (val p)) h = some (.int n) := by
  obtain ⟨v,k⟩ := m
  have x := load_cell k
  rw [hsep_swap] at k
  obtain ⟨l,f,d,rfl,m,_⟩ := k
  exact load_iff.mpr ⟨v,x,l,f,d,rfl,m,trivial⟩

theorem credit :
    Triple (Resource (decision q r k true) (Upper (Atom (ticket p a n))))
      [cmd| *r := *r + **p]
      (Resource (decision q r (k+n) true) (Upper (Atom (ticket p a n)))) := by
  simp only [resource_upper_atom,decision,↓reduceIte]
  rw [hsep_comm (ticket p a n), hsep_comm (ticket p a n),
    hsep_assoc,hsep_assoc,hsep_swap (pt q _) (pt r _),hsep_swap (pt q _) (pt r _)]
  apply assign_upper
  intro h m
  have balance := load_cell m
  rw [← hsep_assoc,hsep_comm] at m
  obtain ⟨g,f,d,rfl,t,_⟩ := m
  have amount := (ReadOnly.load (.load (.val p))).frame d (ticket_value p a n t)
  exact ⟨rfl, by simp [arith,balance,amount]⟩

/-- Open the existential only when consuming the temporary record.
The same address is read from the slot and then freed. -/
theorem close (F : HProp Loc) :
    Triple (Resource F (Upper (Atom (ticket p a n))))
      [cmd| free(*p) ;; *p := #()]
      (Upper (Atom (hsep (request p a n) F))) := by
  rw [resource_upper_atom,request,hsep_assoc]
  let part (v : Value Loc) :=
    hsep (pt v (.int n)) (hsep (pt p v) (hsep (pt a (.int n)) F))
  have openTicket : hsep (ticket p a n) F = fun h => ∃ v, part v h := by
    funext h
    apply propext
    simp only [part,hsep_swap (pt _ (.int n)) (pt p _),← hsep_assoc]
    constructor
    · rintro ⟨g,f,d,rfl,⟨v,m⟩,i⟩
      exact ⟨v,g,f,d,rfl,by rwa [hsep_assoc],i⟩
    · rintro ⟨v,g,f,d,rfl,m,i⟩
      exact ⟨g,f,d,rfl,⟨v,by rwa [← hsep_assoc]⟩,i⟩
  rw [openTicket]
  apply upper_exists (A := part)
  intro v
  refine (free_at v (.int n) _ (d := load (val p)) ?_).bind
    (assign_upper p v .unit _ (fun _ _ => ⟨rfl,rfl⟩))
  intro h m
  rw [hsep_swap] at m
  exact load_cell m


theorem state_unique (b : Bool) :
    Upper (Atom (hsep (request p a n) (decision q r k b))) ⊢ᶜ
      Atom (hsep (request p a n) (decision q r k b)) := by
  apply upper_unique
  simp only [request,decision,hsep_assoc]
  apply cell_unique
  apply cell_unique
  cases b
  · simpa only [Bool.false_eq_true,↓reduceIte,hsep_emp] using pt_unique q (.bool false)
  · exact cell_unique _ _ (pt_unique _ _)

/-- The continuation posts the payment only on approval.
After release each branch has one possible heap, so neither outcome
can be lost when other caller-owned resources are attached. -/
theorem settle_spec (service : Triple (Atom (request p a n)) c (Upper (Atom (ticket p a n))))
    (hc : Program c) :
    Triple (Sep (Atom (request p a n))
      (Plus (Atom (decision q r k true)) (Atom (decision q r k false)))) (settle p q r c)
      (Plus (Atom (hsep (request p a n) (decision q r (k+n) true)))
        (Atom (hsep (request p a n) (decision q r k false)))) := by
  have tagged := branch_frame service hc (.load (.val q)) (decision q r k)
    (fun _ _ m => load_cell m) (credit p a q r n k) (skip_spec _)
  have finish (b : Bool) (j : Int) :
      Triple (Resource (decision q r j b) (Upper (Atom (ticket p a n))))
        [cmd| free(*p) ;; *p := #()] (Atom (hsep (request p a n) (decision q r j b))) := by
    exact (close p a n _).weaken (state_unique p a q r n j b)
  exact tagged.bind ((finish true (k+n)).plus (finish false k))

/-- The constructors use the caller's chosen wiring before execution.
A caller can pass coinciding ports. The ownership assertions determine
which such instances have a nonempty precondition. -/
theorem link {m : Nat} {lib : (Fin 2 → Loc) → Cmd Loc}
    (source : Source lib)
    (contract : ∀ θ n, Triple (Atom (request (.loc (θ 0)) (.loc (θ 1)) n)) (lib θ)
      (Upper (Atom (ticket (.loc (θ 0)) (.loc (θ 1)) n))))
    (w : Fin 2 → Fin m) (flag ledger : Fin m) :
    let client := fun ι : Fin m → Loc =>
      settle (.loc (ι (w 0))) (.loc (ι flag)) (.loc (ι ledger)) (lib (ι ∘ w))
    Source client ∧ ∀ ι n k R,
      let p := Value.loc (ι (w 0))
      let a := Value.loc (ι (w 1))
      let q := Value.loc (ι flag)
      let r := Value.loc (ι ledger)
      Triple (Sep (Sep (Atom (request p a n))
          (Plus (Atom (decision q r k true)) (Atom (decision q r k false)))) R)
        (client ι) (Sep (Plus (Atom (hsep (request p a n) (decision q r (k+n) true)))
          (Atom (hsep (request p a n) (decision q r k false)))) R) := by
  intro client
  have made : Source client := by
    have connected := source.reindex w
    unfold client settle
    cmd_source
  refine ⟨made,?_⟩
  intro ι n k R p a q r
  exact independent (settle_spec p a q r n k (contract (ι ∘ w) n)
    (source.program _)) (made.program ι) tight_plus R

end
end CSL.Cmd.Settlement
