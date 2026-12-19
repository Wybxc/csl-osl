import CSL.Loop
import CSL.Receipt

/-! A pluggable admission service. A parked request remains parked forever.
A scheduled request counts down a natural delay before it may use the ledger.
This module reasons only from the two public library contracts. -/
namespace CSL.Queue
noncomputable section
open Receipt

def start : Word := ⟨false,0⟩
def parked : Word := ⟨false,1⟩
def timer (n : Nat) : Word := ⟨false,n+2⟩
def ready : Word := ⟨true,0⟩
def state (w : Word) : Row Word := (w,Heap.emp)
def initial (w : Word) : Bool := w.number == 0

def tick (w : Word) : Word :=
  if w.number = 1 then parked
  else if w.number = 2 then ready
  else timer (w.number - 3)

@[simp] theorem tick_parked : tick parked = parked := rfl
@[simp] theorem tick_zero : tick (timer 0) = ready := rfl
@[simp] theorem tick_succ (n : Nat) : tick (timer (n+1)) = timer n := by
  unfold tick timer
  simp

def scheduled : Word → HProp Word := fun v h => ∃ n, (v,h) = state (timer n)
def allowed : Word → HProp Word := fun v h => (v,h) = state parked ∨ scheduled v h
def entryTest : Word → HProp Word := fun v h => (v,h) = state start ∨ (v,h) = state parked
def batch : Ctx Word :=
  Both (Upper (Atom entryTest)) (Lower (AtRow (state start)))
def valid : Word → HProp Word := fun v h => emp h ∧ (v.accepted = true → v = ready)

structure Planner (k : Comp Word) : Prop where
  program : Prog k
  schedule : Triple (AtRow (state start)) k
    (Both (Upper (Atom allowed)) (Lower (Upper (Atom scheduled))))

def poll (k : Comp Word) := branch initial k (ret tick)
def waitFor (k : Comp Word) := loop waiting (poll k)
def dispatch (k s : Comp Word) (j : Addr) (n : Nat) :=
  waitFor k ;; constVal (request n) ;; submit s j

/-- A replaceable whole loop body. A parked call may have no outcome.
Only start and each timer need a productive alternative. -/
structure Poller (c : Comp Word) : Prop where
  program : Prog c
  preserve : Triple (Upper (Atom fun v h => valid v h ∧ waiting v = true))
    (either c (ret id)) (Upper (Atom valid))
  enter : Triple (AtRow (state start)) c (Lower (Upper (Atom scheduled)))
  count : ∀ n, Triple (AtRow (state (timer n))) c (Lower (AtRow (state (tick (timer n)))))

variable {k s c : Comp Word}

theorem Planner.waitProg (h : Planner k) : Prog (waitFor k) :=
  (.branch initial h.program (.ret tick) : Prog (poll k)).loop waiting

theorem Planner.dispatchProg (h : Planner k) (u : Service s) (j : Addr) (n : Nat) :
    Prog (dispatch k s j n) :=
  .seq (.seq h.waitProg (.constVal _)) (u.submitProg j)

theorem initial_step (k : Comp Word) (m : Nat) (a : Allocator Word) (z) :
    approx waiting (poll k) (m+1) (state start) a z ↔
      (z = none ∧ k (state start) a none) ∨
        ∃ y, k (state start) a (some y) ∧ approx waiting (poll k) m y a z := by
  rw [approx_step (by rfl : waiting (state start).1 = true)]
  simp only [poll, branch_true (by rfl : initial (state start).1 = true)]

theorem tick_step (k : Comp Word) (w : Word) (b : waiting w = true)
    (e : initial w = false) (m : Nat) (a : Allocator Word) (z) :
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
theorem timer_iff (k : Comp Word) (n m : Nat) (a : Allocator Word) (z) :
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
        rw [approx_done (by rfl : waiting (state ready).1 = false)]
        simp
  | succ n ih =>
    cases m with
    | zero => simp [approx,bottom]
    | succ m =>
      rw [tick_step k _ rfl (by simp [initial,timer]),tick_succ,ih]
      exact and_congr (by omega) Iff.rfl

theorem parked_empty (k : Comp Word) (m : Nat) (a : Allocator Word) (z) :
    ¬ approx waiting (poll k) m (state parked) a z := by
  induction m with
  | zero => exact fun h => h
  | succ m ih => rw [tick_step k _ rfl rfl,tick_parked]; exact ih

theorem parked_forever (k : Comp Word) (a : Allocator Word) (z) :
    ¬ waitFor k (state parked) a z := by
  rintro ⟨m,h⟩; exact parked_empty k m a z h

theorem valid_allowed {y} (e : row allowed y) : row valid y := by
  change y = state parked ∨ ∃ n, y = state (timer n) at e
  rcases e with rfl|⟨n,rfl⟩ <;> exact ⟨rfl,by intro bad; contradiction⟩

theorem valid_batch : batch ⊢ᶜ Upper (Atom valid) := by
  intro r h; apply upper_atom.mpr; intro z hz
  have e : z = state start ∨ z = state parked := upper_atom.mp h.1 hz
  rcases e with rfl|rfl <;> exact ⟨rfl,by intro bad; contradiction⟩

theorem preserve_of_bound (upper : Triple (AtRow (state start)) k (Upper (Atom allowed))) :
    Preserves valid waiting (poll k) := by
  rintro ⟨⟨b,n⟩,h⟩ ⟨e,_⟩ w a z f
  change h = Heap.emp at e; subst h
  cases b with
  | true => contradiction
  | false =>
    cases n with
    | zero =>
      change poll k (state start) a z at f
      rw [poll,branch_true (by rfl : initial (state start).1 = true)] at f
      obtain ⟨y,g,u⟩ := (triple_upper_atom_iff.mp upper).1 (r := Group.one (state start))
        (fun _ => Iff.rfl) (x := state start) rfl a z f
      exact ⟨y,g,valid_allowed u⟩
    | succ n =>
      let v : Word := ⟨false,n+1⟩
      change poll k (state v) a z at f
      have off : initial (state v).1 = false := by simp [initial,state,v]
      rw [poll,branch_false off] at f
      refine ⟨state (tick v),f,rfl,?_⟩
      change (tick v).accepted = true → tick v = ready
      unfold tick; split
      · intro bad; contradiction
      · split
        · exact fun _ => rfl
        · intro bad; contradiction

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
theorem Poller.replace_parked {c k : Comp Word} (h : Poller c) (prog : Prog k)
    (keep : Triple (AtRow (state parked)) (either k (ret id)) (Upper (Atom valid))) :
    Poller (branch (fun v => v == parked) k c) where
  program := .branch _ prog h.program
  preserve := by
    apply preserves_iff_skip.mp
    intro x hx w a z f
    cases e : x.1 == parked
    · rw [branch_false (b := fun v => v == parked) e] at f
      exact (preserves_iff_skip.mpr h.preserve) x hx w a z f
    · rw [branch_true (b := fun v => v == parked) e] at f
      have eq : x = state parked := Prod.ext (beq_iff_eq.mp e) hx.1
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
    change (timer n == parked) = false
    rw [beq_eq_false_iff_ne]
    intro bad
    have m : n + 2 = 1 := congrArg Word.number bad
    omega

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
      have off : initial (state (timer n)).1 = false := by simp [state,timer,initial]
      rw [poll,branch_false off]; rfl
    exact t.weaken fun r u => ⟨r,Group.incl_refl _,u⟩

/-- The first step can choose any finite delay. No fixed natural number
bounds all of them. The remaining steps decrease the timer. -/
theorem Poller.wait (h : Poller c) :
    Triple batch (loop waiting c) (AtRow (state ready)) := by
  let A : Nat × Nat → Ctx Word := fun i =>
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
  rintro ⟨⟨b,n⟩,f⟩ ⟨⟨e,q⟩,g⟩
  change f = Heap.emp at e; subst f
  cases b with
  | false => contradiction
  | true => exact Prod.ext (q rfl) rfl

theorem Planner.wait (h : Planner k) : Triple batch (waitFor k) (AtRow (state ready)) :=
  h.poller.wait

theorem Poller.await_ledger (h : Poller c) (j : Addr) (old : Word) :
    Triple (Resource (pt j.val old) batch) (loop waiting c) (AtRow (ready,Heap.cell j old)) := by
  apply (h.wait.frame (h.program.loop waiting) (pt j.val old)).weaken
  intro r p
  rw [pt_loc] at p
  obtain ⟨s,t,_,e⟩ := resource_fixed.mp p
  rw [e,(atRow_iff ..).mp t]
  exact (atRow_iff ..).mpr (Group.ext (by intro x; simp [Group.image,Group.one,attach,state]))

theorem Poller.isolated (h : Poller c) (u : Service s)
    (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (Resource (pt j.val old) batch) R)
      (loop waiting c ;; constVal (request n) ;; submit s j) (Sep (logged j n) R) :=
  (((h.await_ledger j old).bind (Triple.const _ _)).bind (u.client j old n)).independent
    (.seq (.seq (h.program.loop waiting) (.constVal _)) (u.submitProg j)) (tight_atom _) R

theorem Planner.await_ledger (h : Planner k) (j : Addr) (old : Word) :
    Triple (Resource (pt j.val old) batch) (waitFor k) (AtRow (ready,Heap.cell j old)) :=
  h.poller.await_ledger j old

theorem Planner.client (h : Planner k) (u : Service s) (j : Addr) (old : Word) (n : Nat) :
    Triple (Resource (pt j.val old) batch) (dispatch k s j n) (logged j n) :=
  ((h.await_ledger j old).bind (Triple.const _ _)).bind (u.client j old n)

theorem Planner.isolated (h : Planner k) (u : Service s)
    (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (Resource (pt j.val old) batch) R) (dispatch k s j n) (Sep (logged j n) R) :=
  (h.client u j old n).independent (h.dispatchProg u j n) (tight_atom _) R

end
end CSL.Queue
