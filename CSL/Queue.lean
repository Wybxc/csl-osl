import CSL.Loop
import CSL.Receipt

/-! A pluggable admission service. A parked request remains parked forever.
A scheduled request counts down a natural delay before it may use the ledger.
This module reasons only from the two public library contracts. -/
namespace CSL.Queue
noncomputable section
open Receipt

variable {Loc : Type} [InfiniteLoc Loc]

def start : Value Loc := .unit
def parked : Value Loc := .bool false
def timer (n : Nat) : Value Loc := .int n
def ready : Value Loc := .bool true
def state (w : Value Loc) : Row Loc := (w,Heap.emp)
def initial : Value Loc → Bool
  | .unit => true
  | _ => false
def waiting : Value Loc → Bool
  | .bool true => false
  | _ => true
def isParked : Value Loc → Bool
  | .bool false => true
  | _ => false

def tick : Value Loc → Value Loc
  | .int (.ofNat 0) => ready
  | .int (.ofNat (n+1)) => timer n
  | _ => parked

omit [InfiniteLoc Loc] in
@[simp] theorem tick_parked : tick (parked (Loc := Loc)) = parked := rfl
omit [InfiniteLoc Loc] in
@[simp] theorem tick_zero : tick (timer (Loc := Loc) 0) = ready := rfl
omit [InfiniteLoc Loc] in
@[simp] theorem tick_succ (n : Nat) : tick (timer (Loc := Loc) (n+1)) = timer n := rfl

def scheduled : Value Loc → HProp Loc := fun v h => ∃ n, (v,h) = state (timer n)
def allowed : Value Loc → HProp Loc := fun v h => (v,h) = state parked ∨ scheduled v h
def entryTest : Value Loc → HProp Loc := fun v h => (v,h) = state start ∨ (v,h) = state parked
def batch : Ctx Loc :=
  Both (Upper (Atom entryTest)) (Lower (AtRow (state start)))
def valid : Value Loc → HProp Loc := fun v h =>
  emp h ∧ (v = start ∨ v = parked ∨ (∃ n, v = timer n) ∨ v = ready)

structure Planner (k : Comp Loc) : Prop where
  program : Prog k
  schedule : Triple (AtRow (state start)) k
    (Both (Upper (Atom allowed)) (Lower (Upper (Atom scheduled))))

def poll (k : Comp Loc) := branch initial k (ret tick)
def waitFor (k : Comp Loc) := loop waiting (poll k)
def dispatch (k s : Comp Loc) (j : Loc) (n : Nat) :=
  waitFor k ;; constVal (request n) ;; submit s j

/-- A replaceable whole loop body. A parked call may have no outcome.
Only start and each timer need a productive alternative. -/
structure Poller (c : Comp Loc) : Prop where
  program : Prog c
  preserve : Triple (Upper (Atom fun v h => valid v h ∧ waiting v = true))
    (either c (ret id)) (Upper (Atom valid))
  enter : Triple (AtRow (state start)) c (Lower (Upper (Atom scheduled)))
  count : ∀ n, Triple (AtRow (state (timer n))) c (Lower (AtRow (state (tick (timer n)))))

variable {k s c : Comp Loc}

theorem Planner.waitProg (h : Planner k) : Prog (waitFor k) :=
  (.branch initial h.program (.ret tick) : Prog (poll k)).loop waiting

theorem Planner.dispatchProg (h : Planner k) (u : Service s) (j : Loc) (n : Nat) :
    Prog (dispatch k s j n) :=
  .seq (.seq h.waitProg (.constVal _)) (u.submitProg j)

theorem initial_step (k : Comp Loc) (m : Nat) (a : Allocator Loc) (z) :
    approx waiting (poll k) (m+1) (state start) a z ↔
      (z = none ∧ k (state start) a none) ∨
        ∃ y, k (state start) a (some y) ∧ approx waiting (poll k) m y a z := by
  rw [approx_step (by rfl : waiting (state (Loc := Loc) start).1 = true)]
  simp only [poll, branch_true (by rfl : initial (state (Loc := Loc) start).1 = true)]

theorem tick_step (k : Comp Loc) (w : Value Loc) (b : waiting w = true)
    (e : initial w = false) (m : Nat) (a : Allocator Loc) (z) :
    approx waiting (poll k) (m+1) (state w) a z ↔
      approx waiting (poll k) m (state (tick w)) a z := by
  have d : waiting (state w).1 = true := b
  have g : initial (state w).1 = false := e
  rw [approx_step d]
  have hit (u) : poll k (state w) a u ↔ u = some (state (tick w)) := by
    rw [poll,branch_false g]; rfl
  simp only [hit,reduceCtorEq,and_false,false_or,Option.some.injEq,exists_eq_left]

/-- Exact fuel demand; the zero approximation has no results, and even
a state with a false guard takes one unfolding. -/
theorem timer_iff (k : Comp Loc) (n m : Nat) (a : Allocator Loc) (z) :
    approx waiting (poll k) m (state (timer n)) a z ↔
      n + 2 ≤ m ∧ z = some (state ready) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [approx,bottom]
    | succ m =>
      rw [tick_step k _ rfl rfl,tick_zero]
      cases m with
      | zero => simp [approx,bottom]
      | succ m =>
        rw [approx_done (by rfl : waiting (state (Loc := Loc) ready).1 = false)]
        simp
  | succ n ih =>
    cases m with
    | zero => simp [approx,bottom]
    | succ m =>
      rw [tick_step k _ rfl (by simp [initial,timer]),tick_succ,ih]
      exact and_congr (by omega) Iff.rfl

theorem parked_empty (k : Comp Loc) (m : Nat) (a : Allocator Loc) (z) :
    ¬ approx waiting (poll k) m (state parked) a z := by
  induction m with
  | zero => exact fun h => h
  | succ m ih => rw [tick_step k _ rfl rfl,tick_parked]; exact ih

theorem parked_forever (k : Comp Loc) (a : Allocator Loc) (z) :
    ¬ waitFor k (state parked) a z := by
  rintro ⟨m,h⟩; exact parked_empty k m a z h

theorem valid_allowed {y : Row Loc} (e : row allowed y) : row valid y := by
  change y = state parked ∨ ∃ n, y = state (timer n) at e
  rcases e with rfl|⟨n,rfl⟩
  · exact ⟨rfl,.inr (.inl rfl)⟩
  · exact ⟨rfl,.inr (.inr (.inl ⟨n,rfl⟩))⟩

theorem valid_batch : batch (Loc := Loc) ⊢ᶜ Upper (Atom valid) := by
  intro r h; apply upper_atom.mpr; intro z hz
  have e : z = state start ∨ z = state parked := upper_atom.mp h.1 hz
  rcases e with rfl|rfl
  · exact ⟨rfl,.inl rfl⟩
  · exact ⟨rfl,.inr (.inl rfl)⟩

theorem preserve_of_bound (upper : Triple (AtRow (state start)) k (Upper (Atom allowed))) :
    Preserves valid waiting (poll k) := by
  rintro ⟨v,h⟩ ⟨e,m⟩ w a z f
  change h = Heap.emp at e; subst h
  change v = start ∨ v = parked ∨ (∃ n, v = timer n) ∨ v = ready at m
  rcases m with rfl | rfl | ⟨n,rfl⟩ | rfl
  · change k (state start) a z at f
    obtain ⟨y,g,u⟩ := (triple_upper_atom_iff.mp upper).1 (r := Group.one (state start))
      (fun _ => Iff.rfl) (x := state start) rfl a z f
    exact ⟨y,g,valid_allowed u⟩
  · exact ⟨state parked,f,rfl,.inr (.inl rfl)⟩
  · refine ⟨state (tick (timer n)),f,rfl,.inr (.inr ?_)⟩
    cases n with
    | zero => exact .inr rfl
    | succ n => exact .inl ⟨n,rfl⟩
  · contradiction

theorem Planner.live (h : Planner k) : FiniteExit batch waiting (poll k) := by
  intro r p
  refine ⟨state start,lower_atRow.mp p.2,fun a => ?_⟩
  obtain ⟨_,e,g⟩ := h.schedule.forces (w := scheduled) (fun _ m => m.2)
    (r := Group.one (state start)) (fun _ => Iff.rfl)
  change _ = state start at e
  subst_vars
  obtain ⟨y,f,n,l⟩ := g a
  change y = state (timer n) at l; subst y
  exact ⟨n+3,state ready,(initial_step ..).mpr
    (.inr ⟨_,f,(timer_iff ..).mpr ⟨Nat.le_refl _,rfl⟩⟩)⟩

/-- Swap the implementation for a parked call. Its contract allows it
to wait forever, but every actual return has to preserve the invariant. -/
theorem Poller.replace_parked {c k : Comp Loc} (h : Poller c) (prog : Prog k)
    (keep : Triple (AtRow (state parked)) (either k (ret id)) (Upper (Atom valid))) :
    Poller (branch isParked k c) where
  program := .branch _ prog h.program
  preserve := by
    apply preserves_iff_skip.mp
    intro x hx w a z f
    cases e : isParked x.1
    · rw [branch_false (b := isParked) e] at f
      exact (preserves_iff_skip.mpr h.preserve) x hx w a z f
    · rw [branch_true (b := isParked) e] at f
      have ep : x.1 = parked := by
        cases t : x.1 with
        | bool b => cases b <;> simp_all [isParked,parked]
        | _ => simp [t,isParked] at e
      have eq : x = state parked := Prod.ext ep hx.1
      subst x
      exact (triple_upper_atom_iff.mp keep).1 (r := Group.one (state parked))
        (fun _ => Iff.rfl) (x := state parked) rfl a z ((either_eval ..).mpr (.inl f))
  enter := by
    apply h.enter.ifFalse
    intro r u; apply upper_atom.mpr; intro x hx
    have e : x = state start := (u x).mp hx
    subst x; rfl
  count n := by
    apply (h.count n).ifFalse
    intro r u; apply upper_atom.mpr; intro x hx
    have e : x = state (timer n) := (u x).mp hx
    subst x
    rfl

theorem Planner.poller (h : Planner k) : Poller (poll k) where
  program := .branch _ h.program (.ret _)
  preserve := preserves_iff_skip.mp (preserve_of_bound (h.schedule.weaken fun _ u => u.1))
  enter := by
    unfold poll
    apply (h.schedule.weaken fun _ u => u.2).ifTrue
    intro r u; apply upper_atom.mpr; intro x hx
    have e : x = state start := (u x).mp hx
    subst x; rfl
  count n := by
    have t : Triple (AtRow (state (timer n))) (poll k) (AtRow (state (tick (timer n)))) := by
      apply Triple.point; intro a z
      have off : initial (state (Loc := Loc) (timer n)).1 = false := rfl
      rw [poll,branch_false off]; rfl
    exact t.weaken fun r u => ⟨r,Group.incl_refl _,u⟩

/-- The first step can choose any finite delay. No fixed natural number
bounds all of them. The remaining steps decrease the timer. -/
theorem Poller.wait (h : Poller c) :
    Triple batch (loop waiting c) (AtRow (state ready)) := by
  let A : Nat × Nat → Ctx Loc := fun i =>
    AtRow (state (if i.1 = 0 then timer i.2 else start))
  have t : Triple batch (loop waiting c) (Upper (Atom (exitTest valid waiting))) := by
    apply Triple.while_descent (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf A valid_batch h.preserve
    · exact fun _ u => .inr ⟨(1,0),u.2⟩
    rintro ⟨i,n⟩
    cases i with
    | succ i =>
      apply h.enter.consequence (fun _ u => u.1)
      intro r m
      obtain ⟨x,hx,l,e⟩ := lower_upper_atom.mp m
      change x = state (timer l) at e
      subst x
      exact .inr ⟨(0,l),.left _ _ (Nat.zero_lt_succ i),lower_atRow.mpr hx⟩
    | zero =>
      apply (h.count n).consequence (fun _ u => u.1)
      intro r m
      cases n with
      | zero => exact .inl (lower_upper_atom.mpr ⟨_,lower_atRow.mp m,rfl⟩)
      | succ n =>
        rw [tick_succ] at m
        exact .inr ⟨(0,n),.right _ (Nat.lt_succ_self n),m⟩
  apply t.only
  rintro ⟨v,f⟩ ⟨⟨e,q⟩,g⟩
  change f = Heap.emp at e; subst f
  change v = start ∨ v = parked ∨ (∃ n, v = timer n) ∨ v = ready at q
  rcases q with rfl|rfl|⟨n,rfl⟩|rfl <;> first | rfl | contradiction

theorem Planner.wait (h : Planner k) : Triple batch (waitFor k) (AtRow (state ready)) :=
  h.poller.wait

theorem Poller.await_ledger (h : Poller c) (j : Loc) (old : Value Loc) :
    Triple (Resource (pt (Value.loc j) old) batch) (loop waiting c) (AtRow (ready,Heap.cell j old)) := by
  apply (h.wait.frame (h.program.loop waiting) (pt (Value.loc j) old)).weaken
  intro r p
  rw [pt_loc] at p
  obtain ⟨s,t,_,e⟩ := resource_fixed.mp p
  rw [e,(atRow_iff ..).mp t]
  exact (atRow_iff ..).mpr (Group.ext (by intro x; simp [Group.image,Group.one,attach,state]))

theorem Poller.isolated (h : Poller c) (u : Service s)
    (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (Resource (pt (Value.loc j) old) batch) R)
      (loop waiting c ;; constVal (request n) ;; submit s j) (Sep (logged j n) R) :=
  (((h.await_ledger j old).bind (Triple.const _ _)).bind (u.client j old n)).independent
    (.seq (.seq (h.program.loop waiting) (.constVal _)) (u.submitProg j)) (tight_atom _) R

theorem Planner.await_ledger (h : Planner k) (j : Loc) (old : Value Loc) :
    Triple (Resource (pt (Value.loc j) old) batch) (waitFor k) (AtRow (ready,Heap.cell j old)) :=
  h.poller.await_ledger j old

theorem Planner.client (h : Planner k) (u : Service s) (j : Loc) (old : Value Loc) (n : Nat) :
    Triple (Resource (pt (Value.loc j) old) batch) (dispatch k s j n) (logged j n) :=
  ((h.await_ledger j old).bind (Triple.const _ _)).bind (u.client j old n)

theorem Planner.isolated (h : Planner k) (u : Service s)
    (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (Resource (pt (Value.loc j) old) batch) R) (dispatch k s j n) (Sep (logged j n) R) :=
  (h.client u j old n).independent (h.dispatchProg u j n) (tight_atom _) R

end
end CSL.Queue
