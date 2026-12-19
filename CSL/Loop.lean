import CSL.Branch
import CSL.Coverage

/-! A concrete, constructive while operator. It tests the current value, runs
the body (which can access the heap), then tests its result. The allocator
does not change. We prove preservation of arbitrary nonempty joins in the
recursive argument, and the least fixed point and finite exit principles. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {I : Type}
  {b : Value Loc → Bool} {c k l : Comp Loc} {P : Ctx Loc} {p : Value Loc → HProp Loc}

def Below (c k : Comp Loc) := ∀ x a z, c x a z → k x a z
def turn (b : Value Loc → Bool) (c k : Comp Loc) := branch b (c ;; k) (ret id)
def approx (b : Value Loc → Bool) (c : Comp Loc) : Nat → Comp Loc
  | 0 => bottom
  | n+1 => turn b c (approx b c n)
def loop (b : Value Loc → Bool) (c : Comp Loc) := choice (approx b c)

theorem turn_step {x : Row Loc} (e : b x.1 = true) :
    turn b c k x = (c ;; k) x := branch_true e
theorem turn_done {x : Row Loc} (e : b x.1 = false) :
    turn b c k x = pure x := by
  rw [turn,branch_false e]; rfl

theorem turn_mono (b : Value Loc → Bool) (c : Comp Loc) (h : Below k l) :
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

theorem turn_union [Nonempty I] (b : Value Loc → Bool) (c : Comp Loc) (ks : I → Comp Loc) :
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

theorem approx_mono (b : Value Loc → Bool) (c : Comp Loc) (n : Nat) :
    Below (approx b c n) (approx b c (n+1)) := by
  induction n with
  | zero => exact fun _ _ _ h => False.elim h
  | succ _ ih => exact turn_mono b c ih

theorem loop_eq (b : Value Loc → Bool) (c : Comp Loc) : loop b c = turn b c (loop b c) := by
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

theorem Prog.approx (hc : Prog c) (b : Value Loc → Bool) (n : Nat) : Prog (CSL.approx b c n) := by
  induction n with
  | zero => exact .bottom
  | succ n ih => exact .branch b (.seq hc ih) (.ret _)

theorem Prog.loop (hc : Prog c) (b : Value Loc → Bool) : Prog (CSL.loop b c) :=
  .choice (hc.approx b)

theorem approx_done {x : Row Loc} (e : b x.1 = false) (n : Nat) (a : Allocator Loc) (z) :
    approx b c (n+1) x a z ↔ z = some x := by
  rw [approx,turn_done e]; rfl

theorem approx_step {x : Row Loc} (e : b x.1 = true) (n : Nat) (a : Allocator Loc) (z) :
    approx b c (n+1) x a z ↔
      (z = none ∧ c x a none) ∨ ∃ y, c x a (some y) ∧ approx b c n y a z := by
  rw [approx,turn_step e]
  exact Outcome.bind_mem (c x a) (fun y => approx b c n y a) z

theorem loop_done {x : Row Loc} (e : b x.1 = false) (a : Allocator Loc) (z) :
    loop b c x a z ↔ z = some x := by
  rw [loop_eq,turn_done e]; rfl

theorem loop_step {x : Row Loc} (e : b x.1 = true) (a : Allocator Loc) (y : Row Loc) :
    loop b c x a (some y) ↔ ∃ u, c x a (some u) ∧ loop b c u a (some y) := by
  have eq : loop b c x = (c ;; loop b c) x :=
    (congrFun (loop_eq b c) x).trans (turn_step e)
  rw [eq]; exact seq_normal

/-- Group two iterations into one body. The intermediate guard is
essential. Equality includes faults, empty outcomes, and every allocator. -/
theorem loop_pair (b : Value Loc → Bool) (c : Comp Loc) :
    loop b (c ;; branch b c (ret id)) = loop b c := by
  let d := c ;; branch b c (ret id)
  have stop (g : Comp Loc) (x : Row Loc) (off : b x.1 = false) : loop b g x = pure x := by
    rw [loop_eq,turn_done off]
  have pair (g : Comp Loc) (h : ∀ x : Row Loc, b x.1 = false → g x = pure x) :
      turn b d g = turn b c (turn b c g) := by
    have tail : branch b c (ret id) ;; g = turn b c g := by
      funext x
      cases e : b x.1
      · rw [turn_done e,seq,branch_false e]
        change (pure x >>= g) = pure x
        rw [pure_bind,h x e]
      · rw [turn_step e,seq,branch_true e]; rfl
    change branch b ((c ;; branch b c (ret id)) ;; g) (ret id) =
      branch b (c ;; turn b c g) (ret id)
    rw [seq_assoc,tail]
  have small : Below (loop b d) (loop b c) := by
    apply loop_least
    rw [pair _ (stop c),← loop_eq b c,← loop_eq b c]
    exact fun _ _ _ => id
  have fix : loop b d = turn b c (turn b c (loop b d)) :=
    (loop_eq b d).trans (pair _ (stop d))
  have le : Below (loop b d) (turn b c (loop b d)) := by
    apply loop_least
    rw [pair _ (fun _ e => turn_done e),← fix]
    exact fun _ _ _ => id
  have large : Below (loop b c) (loop b d) := by
    apply loop_least
    have t := turn_mono b c le
    rw [← fix] at t
    exact t
  funext x a z; exact propext ⟨small x a z,large x a z⟩

/-- The invariant is a safety obligation. It need not prove body progress. -/
def Preserves (p : Value Loc → HProp Loc) (b : Value Loc → Bool) (c : Comp Loc) :=
  ∀ x, row p x → b x.1 = true → ∀ a z, c x a z → ∃ y, z = some y ∧ row p y

/-- The skip choice is used only in the proof. It supplies progress on
a row whose body might have no outcome. It cannot hide a fault. -/
theorem preserves_iff_skip :
    Preserves p b c ↔
    Triple (Upper (Atom fun v h => p v h ∧ b v = true))
      (either c (ret id)) (Upper (Atom p)) := by
  have skip : Triple (Upper (Atom fun v h => p v h ∧ b v = true))
      (ret id) (Upper (Atom p)) := by
    apply (Triple.identity _).weaken
    intro r u; exact upper_atom.mpr (fun _ h => (upper_atom.mp u h).1)
  rw [skip.either_iff_bound]
  constructor
  · intro t _ u x h
    exact t x (upper_atom.mp u h).1 (upper_atom.mp u h).2
  · intro ub x hx e
    exact ub (r := Group.one x) (upper_atom.mpr (by rintro _ rfl; exact ⟨hx,e⟩))
      (x := x) rfl

theorem Preserves.pair (h : Preserves p b c) :
    Preserves p b (c ;; branch b c (ret id)) := by
  intro x hx on' a z u
  rcases (Outcome.bind_mem (c x a) (fun y => branch b c (ret id) y a) z).mp u with
    ⟨_,bad⟩ | ⟨y,k,t⟩
  · obtain ⟨_,e,_⟩ := h x hx on' a none bad
    contradiction
  · obtain ⟨w,g,m⟩ := h x hx on' a _ k
    cases Option.some.inj g
    cases e : b y.1
    · rw [branch_false e] at t; exact ⟨y,t,m⟩
    · rw [branch_true e] at t; exact h y m e a z t

def exitTest (p : Value Loc → HProp Loc) (b : Value Loc → Bool) : Value Loc → HProp Loc :=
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
def FiniteExit (P : Ctx Loc) (b : Value Loc → Bool) (c : Comp Loc) :=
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

/-- Only one subfamily has to make progress. The nonempty subfamily may
change from step to step. Restrict the actual indexed execution each time
so the same allocator is used throughout a run. -/
theorem Triple.while_descent {lt : I → I → Prop} (wf : WellFounded lt)
    (A : I → Ctx Loc) (init : P ⊢ᶜ Upper (Atom p))
    (keep : Triple (Upper (Atom fun v h => p v h ∧ b v = true))
      (CSL.either c (CSL.ret id)) (Upper (Atom p)))
    (start : P ⊢ᶜ fun r => Lower (Upper (Atom (guardAt b false))) r ∨
      ∃ i, Lower (A i) r)
    (move : ∀ i, Triple (Both (A i) (Upper (Atom (guardAt b true)))) c
      (fun r => Lower (Upper (Atom (guardAt b false))) r ∨
        ∃ j, lt j i ∧ Lower (A j) r)) :
    Triple P (loop b c) (Upper (Atom (exitTest p b))) := by
  apply ((preserves_iff_skip.mpr keep).bound init).triple
  have stop {X r} (h : Sees X r) (u : Lower (Upper (Atom (guardAt b false))) r) :
      ∃ y, observe (extend (loop b c) X) (some y) := by
    obtain ⟨x,hx,e⟩ := lower_upper_atom.mp u
    obtain ⟨a,ha⟩ := origin h hx
    exact ⟨x,a,step.mpr ⟨x,ha,(loop_done e a _).mpr rfl⟩⟩
  have smaller (i : I) : ∀ ⦃X : Collect Loc⦄ ⦃r⦄, Sees X r → Lower (A i) r →
      ∃ y, observe (extend (loop b c) X) (some y) := by
    induction i using wf.induction with
    | h i ih =>
      rintro X r h ⟨s,d,w⟩
      by_cases done : Lower (Upper (Atom (guardAt b false))) r
      · exact stop h done
      have on : Upper (Atom (guardAt b true)) s := by
        apply upper_atom.mpr
        intro x hx
        cases e : b x.1
        · exact (done (lower_upper_atom.mpr ⟨x,d hx,e⟩)).elim
        · exact e
      obtain ⟨u,g,m⟩ := (move i).run (restrict_sees h d) ⟨w,on⟩
      have later : ∃ y, observe (extend (loop b c) (extend c (restrict X s))) (some y) := by
        rcases m with hit|⟨j,ltj,n⟩
        · exact stop g hit
        · exact ih j ltj g n
      obtain ⟨y,a,t⟩ := later
      obtain ⟨z,hz,k⟩ := step.mp t
      obtain ⟨x,hx,f⟩ := step.mp hz
      have test : b x.1 = true := upper_atom.mp on ((restrict_mem ..).mp hx).2
      exact ⟨y,a,step.mpr ⟨x,restrict_sub _ _ hx,(loop_step test a y).mpr ⟨z,f,k⟩⟩⟩
  intro X r h hr
  rcases start hr with hit|⟨i,w⟩
  · exact stop h hit
  · exact smaller i h w


/-- A sufficient two-call contract. The answer just after the first
call need not have any public description giving progress on its own. -/
theorem Triple.while_two {W : Ctx Loc} (init : P ⊢ᶜ Upper (Atom p))
    (keep : Triple (Upper (Atom fun v h => p v h ∧ b v = true))
      (CSL.either c (CSL.ret id)) (Upper (Atom p)))
    (start : P ⊢ᶜ fun r => Lower (Upper (Atom (guardAt b false))) r ∨ Lower W r)
    (move : Triple (Both W (Upper (Atom (guardAt b true))))
      (c ;; CSL.branch b c (CSL.ret id)) (Lower (Upper (Atom (guardAt b false))))) :
    Triple P (loop b c) (Upper (Atom (exitTest p b))) := by
  rw [← loop_pair]
  apply Triple.while_descent Nat.lt_wfRel.wf (fun _ => W) init
    (preserves_iff_skip.mp (preserves_iff_skip.mpr keep).pair)
  · intro r m
    exact (start m).imp_right (fun u => ⟨0,u⟩)
  · exact fun _ => move.weaken fun _ h => Or.inl h

end
end CSL
