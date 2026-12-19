import CSL.Branch
import CSL.Coverage

/-! A concrete, constructive while operator. It tests the current value, runs
the body (which can access the heap), then tests its result. The allocator
does not change. We prove preservation of arbitrary nonempty joins in the
recursive argument, and the least fixed point and finite exit principles. -/
namespace CSL
noncomputable section
variable {V : Type} [Space V] {I : Type}
  {b : V → Bool} {c k l : Comp V} {P : Ctx V} {p : V → HProp V}

def Below (c k : Comp V) := ∀ x a z, c x a z → k x a z
def turn (b : V → Bool) (c k : Comp V) := branch b (c ;; k) (ret id)
def approx (b : V → Bool) (c : Comp V) : Nat → Comp V
  | 0 => bottom
  | n+1 => turn b c (approx b c n)
def loop (b : V → Bool) (c : Comp V) := choice (approx b c)

theorem turn_step {x : Row V} (e : b x.1 = true) :
    turn b c k x = (c ;; k) x := branch_true e
theorem turn_done {x : Row V} (e : b x.1 = false) :
    turn b c k x = pure x := by
  rw [turn,branch_false e]; rfl

theorem turn_mono (b : V → Bool) (c : Comp V) (h : Below k l) :
    Below (turn b c k) (turn b c l) := by
  intro x a z
  cases e : b x.1
  · rw [turn_done e,turn_done e]; exact id
  · rw [turn_step e,turn_step e]
    intro u
    apply (Outcome.bind_mem (c x a) (fun y => l y a) z).mpr
    rcases (Outcome.bind_mem (c x a) (fun y => k y a) z).mp u with bad|⟨y,v,w⟩
    · exact .inl bad
    · exact .inr ⟨y,v,h y a z w⟩

theorem turn_union [Nonempty I] (b : V → Bool) (c : Comp V) (ks : I → Comp V) :
    turn b c (choice ks) = choice (fun i => turn b c (ks i)) := by
  funext x a z
  apply propext
  change _ ↔ ∃ i, turn b c (ks i) x a z
  obtain ⟨i⟩ := ‹Nonempty I›
  cases e : b x.1
  · simp only [turn_done e]; exact ⟨fun h => ⟨i,h⟩,by rintro ⟨_,h⟩; exact h⟩
  · simp only [turn_step e,seq,extend_apply,Outcome.bind_mem]
    constructor
    · rintro (bad|⟨y,u,j,v⟩)
      · exact ⟨i,.inl bad⟩
      · exact ⟨j,.inr ⟨y,u,v⟩⟩
    · rintro ⟨j,bad|⟨y,u,v⟩⟩
      · exact .inl bad
      · exact .inr ⟨y,u,j,v⟩

theorem approx_mono (b : V → Bool) (c : Comp V) (n : Nat) :
    Below (approx b c n) (approx b c (n+1)) := by
  induction n with
  | zero => exact fun _ _ _ h => False.elim h
  | succ _ ih => exact turn_mono b c ih

theorem loop_eq (b : V → Bool) (c : Comp V) : loop b c = turn b c (loop b c) := by
  unfold loop; rw [turn_union]
  funext x a z; apply propext
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact False.elim h
    | succ n => exact ⟨n,h⟩
  · rintro ⟨n,h⟩; exact ⟨n+1,h⟩

theorem loop_least (h : Below (turn b c k) k) : Below (loop b c) k := by
  have le (n) : Below (approx b c n) k := by
    induction n with
    | zero => exact fun _ _ _ u => False.elim u
    | succ n ih => exact fun x a z u => h x a z (turn_mono b c ih x a z u)
  rintro x a z ⟨n,u⟩
  exact le n x a z u

theorem Prog.approx (hc : Prog c) (b : V → Bool) (n : Nat) : Prog (CSL.approx b c n) := by
  induction n with
  | zero => exact .bottom
  | succ n ih => exact .branch b (.seq hc ih) (.ret _)

theorem Prog.loop (hc : Prog c) (b : V → Bool) : Prog (CSL.loop b c) :=
  .choice (hc.approx b)

theorem approx_done {x : Row V} (e : b x.1 = false) (n : Nat) (a : Allocator V) (z) :
    approx b c (n+1) x a z ↔ z = some x := by
  rw [approx,turn_done e]; rfl

theorem approx_step {x : Row V} (e : b x.1 = true) (n : Nat) (a : Allocator V) (z) :
    approx b c (n+1) x a z ↔
      (z = none ∧ c x a none) ∨ ∃ y, c x a (some y) ∧ approx b c n y a z := by
  rw [approx,turn_step e]
  exact Outcome.bind_mem (c x a) (fun y => approx b c n y a) z

theorem loop_done {x : Row V} (e : b x.1 = false) (a : Allocator V) (z) :
    loop b c x a z ↔ z = some x := by
  rw [loop_eq,turn_done e]; rfl

theorem loop_step {x : Row V} (e : b x.1 = true) (a : Allocator V) (y : Row V) :
    loop b c x a (some y) ↔ ∃ u, c x a (some u) ∧ loop b c u a (some y) := by
  have eq : loop b c x = (c ;; loop b c) x :=
    (congrFun (loop_eq b c) x).trans (turn_step e)
  rw [eq]; exact seq_normal

/-- The invariant is a safety obligation. It need not prove body progress. -/
def Preserves (p : V → HProp V) (b : V → Bool) (c : Comp V) :=
  ∀ x, row p x → b x.1 = true → ∀ a z, c x a z → ∃ y, z = some y ∧ row p y

def exitTest (p : V → HProp V) (b : V → Bool) : V → HProp V :=
  fun v h => p v h ∧ b v = false

theorem Preserves.approx_exit (h : Preserves p b c) (n : Nat) :
    ∀ x, row p x → ∀ a z, approx b c n x a z → ∃ y, z = some y ∧ row (exitTest p b) y := by
  induction n with
  | zero => exact fun _ _ _ _ u => False.elim u
  | succ n ih =>
    intro x hx a z u
    cases e : b x.1
    · exact ⟨x,(approx_done e ..).mp u,hx,e⟩
    · rcases (approx_step e ..).mp u with ⟨_,bad⟩|⟨y,v,w⟩
      · obtain ⟨_,bad',_⟩ := h x hx e a _ bad; contradiction
      · obtain ⟨y',g,m⟩ := h x hx e a _ v
        cases Option.some.inj g
        exact ih y m a z w

theorem Preserves.bound (h : Preserves p b c) (init : P ⊢ᶜ Upper (Atom p)) :
    BoundedBy P (loop b c) (exitTest p b) := by
  rintro _ u x hx a z ⟨n,e⟩
  exact h.approx_exit n x (upper_atom.mp (init u) hx) a z e

/-- An exact progress obligation, not a uniform unrolling bound. -/
def FiniteExit (P : Ctx V) (b : V → Bool) (c : Comp V) :=
  ∀ ⦃r⦄, P r → ∃ x, r.has x ∧ ∀ a, ∃ n y, approx b c n x a (some y)

theorem loop_progress_iff (h : Preserves p b c) (init : P ⊢ᶜ Upper (Atom p)) :
    Triple P (loop b c) (Upper (Atom (exitTest p b))) ↔ FiniteExit P b c := by
  rw [triple_upper_atom_iff]
  constructor
  · rintro ⟨_,d⟩ r hr
    obtain ⟨x,hx,w⟩ := d hr
    refine ⟨x,hx,fun a => ?_⟩
    obtain ⟨y,⟨n,f⟩,_⟩ := w a
    exact ⟨n,y,f⟩
  · intro d
    refine ⟨h.bound init,?_⟩
    intro r hr
    obtain ⟨x,hx,w⟩ := d hr
    refine ⟨x,hx,fun a => ?_⟩
    obtain ⟨n,y,f⟩ := w a
    obtain ⟨_,e,u⟩ := h.approx_exit n x (upper_atom.mp (init hr) hx) a _ f
    cases Option.some.inj e
    exact ⟨y,⟨n,f⟩,u⟩

/-- A compositional convenience rule. Body progress on each enabled row
is sufficient for preservation, but loop progress has a separate witness. -/
theorem Triple.whileRule
    (step : Triple (Upper (Atom fun v h => p v h ∧ b v = true)) c (Upper (Atom p)))
    (init : P ⊢ᶜ Upper (Atom p)) (live : FiniteExit P b c) :
    Triple P (loop b c) (Upper (Atom (exitTest p b))) := by
  have h : Preserves p b c := by
    intro x hx e a z u
    exact (triple_upper_atom_iff.mp step).1 (r := Group.one x)
      (upper_atom.mpr (by rintro _ rfl; exact ⟨hx,e⟩)) (x := x) rfl a z u
  exact (loop_progress_iff h init).mpr live

end
end CSL
