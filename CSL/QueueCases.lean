import CSL.Queue
import CSL.ReceiptCases

/-! External wait times and internal nondeterministic choices have
different progress bounds. Neither is obtained by inspecting a location. -/
namespace CSL.Queue
noncomputable section
open Receipt HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

def instant : Comp Loc := constVal (timer 0)
def delay : Comp Loc := choice fun n => constVal (timer n)
theorem delay_code : (choices (fun n : Nat => [heap| #n]) : Expr Loc).run = delay := rfl
def park : Comp Loc := constVal parked
def congested : Comp Loc := either park delay

theorem scheduled_ok {k : Comp Loc} (h : Prog k)
    (t : Triple (AtRow (state start)) k (Upper (Atom scheduled))) : Planner k := by
  refine ⟨h,t.weaken ?_⟩
  intro r e; obtain ⟨x,hx⟩ := r.live
  exact ⟨upper_atom.mpr (fun _ u => .inr (upper_atom.mp e u)),
    lower_upper_atom.mpr ⟨x,hx,upper_atom.mp e hx⟩⟩

theorem instant_ok : Planner (instant (Loc := Loc)) :=
  scheduled_ok (.constVal _) ((Triple.const _ _).eachOut ⟨0,rfl⟩)

theorem delay_ok : Planner (delay (Loc := Loc)) := by
  apply scheduled_ok (.choice fun _ => .constVal _)
  apply (Triple.choice (B := fun n => AtRow (state (timer n)))
    (fun n => Triple.const (state start) (timer n))).weaken
  rintro _ ⟨s,rfl,u⟩
  apply upper_atom.mpr
  rintro y ⟨n,h⟩; exact ⟨n,(u n y).mp h⟩

theorem park_bound : Triple (AtRow (state (Loc := Loc) start)) park (Upper (Atom allowed)) :=
  (Triple.const _ _).eachOut (.inl rfl)

theorem congested_ok : Planner (congested (Loc := Loc)) := by
  refine ⟨.either (.constVal _) delay_ok.program,
    (park_bound.either delay_ok.schedule).weaken ?_⟩
  intro _ e
  obtain ⟨s,t,rfl,l,r,d⟩ := plus_iff.mp e
  obtain ⟨x,hx,w⟩ := lower_upper_atom.mp d
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨x,.inr hx,w⟩⟩
  rintro _ (h|h)
  · exact upper_atom.mp l h
  · exact upper_atom.mp r h

theorem one_batch : batch (Loc := Loc) (Group.one (state start)) := by
  refine ⟨upper_atom.mpr ?_,lower_atRow.mpr rfl⟩
  rintro _ rfl; exact .inl rfl

def jobs : Cap Loc := (Group.one (state start)).union (Group.one (state parked))

theorem two_jobs : batch (Loc := Loc) jobs := by
  refine ⟨upper_atom.mpr ?_,lower_atRow.mpr (.inl rfl)⟩
  rintro _ (rfl|rfl)
  · exact .inl rfl
  · exact .inr rfl

theorem starts_with_ledger (j : Loc) (old : Value Loc) :
    Resource (pt (Value.loc j) old) batch (jobs.image (fun x => attach x (Heap.cell j old))) := by
  rw [pt_loc]
  refine resource_fixed.mpr ⟨jobs,two_jobs,?_,rfl⟩
  rintro _ (rfl|rfl) <;> exact Heap.emp_disj _

theorem two_libraries (j : Loc) (old : Value Loc) (n : Nat) :
    Triple (Resource (pt (Value.loc j) old) batch) (dispatch congested buffered j n) (logged j n) :=
  congested_ok.client buffered_ok j old n

theorem actual_batch (j : Loc) (old : Value Loc) (n : Nat) (a : Allocator Loc) :
    ∃ r, Sees (extend (dispatch congested buffered j n)
      (fixed a (jobs.image (fun x => attach x (Heap.cell j old))))) r ∧ logged j n r :=
  (two_libraries j old n).run (fixed_sees a _) (starts_with_ledger j old)

/-- Each natural delay is possible, independently of the policy. -/
theorem delay_at (n : Nat) (a : Allocator Loc) :
    delay (state start) a (some (state (timer n))) := ⟨n,rfl⟩

/-- In the internal choice, zero is among the alternatives. Three
unfoldings already give the complete visible exit from start. -/
theorem delay_fuel (m : Nat) (a : Allocator Loc) (z) :
    approx waiting (poll delay) m (state start) a z ↔
      3 ≤ m ∧ z = some (state ready) := by
  cases m with
  | zero => simp [approx,bottom]
  | succ m =>
    rw [initial_step]
    constructor
    · rintro (⟨_,_,bad⟩ | ⟨y,⟨n,eq⟩,u⟩)
      · contradiction
      · have r : y = state (timer n) := Option.some.inj eq
        subst y
        obtain ⟨d,t⟩ := (timer_iff ..).mp u
        exact ⟨by omega,t⟩
    · rintro ⟨d,t⟩
      exact .inr ⟨_,delay_at 0 a,(timer_iff ..).mpr ⟨by omega,t⟩⟩

/-- A single polling implementation terminates from every externally
supplied timer. The group need not have a maximum timer. -/
theorem scheduled_wait (k : Comp Loc) :
    Triple (Upper (Atom scheduled)) (waitFor k) (AtRow (state ready)) := by
  rw [← upper_atRow]
  apply Triple.rows
  rintro x ⟨n,e⟩
  change x = state (timer n) at e
  subst x
  change Triple _ _ (Upper (AtRow (state ready)))
  rw [upper_atRow]
  apply Triple.point
  intro a z
  constructor
  · rintro ⟨m,h⟩; exact ((timer_iff ..).mp h).2
  · intro h; exact ⟨n+2,(timer_iff ..).mpr ⟨Nat.le_refl _,h⟩⟩

/-- In contrast, each singleton external timer is an admissible group.
No fixed unfolding can meet even collective progress on all such groups. -/
theorem no_uniform_fuel (k : Comp Loc) (m : Nat) (Q : Ctx Loc) :
    ¬ Triple (Upper (Atom scheduled)) (approx waiting (poll k) m) Q := by
  intro t
  have u : Upper (Atom scheduled) (Group.one (state (Loc := Loc) (timer m))) := by
    apply upper_atom.mpr; rintro _ rfl; exact ⟨m,rfl⟩
  obtain ⟨_,h⟩ := t.progress .allFree u
  have bad := ((timer_iff ..).mp h).1
  omega

theorem no_start (k : Comp Loc) (Q : Ctx Loc) :
    ¬ Triple (Upper (Atom entryTest)) (waitFor k) Q := by
  intro t
  have p : Upper (Atom (entryTest (Loc := Loc))) (Group.one (state parked)) := by
    apply upper_atom.mpr; rintro _ rfl; exact .inr rfl
  obtain ⟨y,h⟩ := t.progress Allocator.allFree p
  exact parked_forever _ _ _ h

theorem park_empty (m : Nat) (a : Allocator Loc) (z) :
    ¬ approx waiting (poll park) m (state start) a z := by
  cases m with
  | zero => exact fun h => h
  | succ m =>
    rw [initial_step]
    rintro (⟨_,bad⟩ | ⟨y,u,w⟩)
    · change none = some _ at bad; contradiction
    · have e : y = state parked := Option.some.inj u
      subst y; exact parked_empty _ _ _ _ w

theorem no_schedule (Q : Ctx Loc) : ¬ Triple batch (waitFor park) Q := by
  intro t
  obtain ⟨y,m,h⟩ := t.progress Allocator.allFree one_batch
  exact park_empty _ _ _ h

theorem safety_without_progress :
    Prog (waitFor (Loc := Loc) park) ∧ BoundedBy (batch (Loc := Loc)) (waitFor park) (exitTest valid waiting) ∧
      ¬ Triple (batch (Loc := Loc)) (waitFor park) (Upper (Atom (exitTest valid waiting))) :=
  ⟨(.branch initial (.constVal _) (.ret tick) : Prog (poll park)).loop waiting,
    (preserve_of_bound park_bound).bound valid_batch,no_schedule _⟩

/-- No individual normal return is implied by the successful group call:
a parked row contributes no result, while this actual two-row group works. -/
theorem collective_not_pointwise (a : Allocator Loc) :
    (∃ r, Sees (extend (waitFor congested) (fixed a jobs)) r ∧ AtRow (state ready) r) ∧
    (∀ z, ¬ waitFor congested (state parked) a z) :=
  ⟨congested_ok.wait.run (fixed_sees a _) two_jobs,parked_forever congested a⟩

/-- The body itself may block forever, even before a second iteration. -/
def blocking (k : Comp Loc) := branch isParked bottom (poll k)

theorem blocking_ok {k : Comp Loc} (h : Planner k) : Poller (blocking k) := by
  apply h.poller.replace_parked .bottom
  have t : Triple (AtRow (state (Loc := Loc) parked)) (ret id) (Upper (Atom valid)) := by
    apply (Triple.identity _).weaken
    intro r p; apply upper_atom.mpr; intro x hx
    have eq : x = state parked := (p x).mp hx
    subst x; exact ⟨rfl,.inr (.inl rfl)⟩
  exact t.either_iff_bound.mpr (by intro _ _ _ _ _ _ u; exact u.elim)

theorem blocking_no_step (k : Comp Loc) (Q : Ctx Loc) :
    ¬ Triple (Upper (Atom fun v h => valid v h ∧ waiting v = true)) (blocking k) Q := by
  intro t
  have a : Upper (Atom fun v h => valid (Loc := Loc) v h ∧ waiting v = true)
      (Group.one (state parked)) := by
    apply upper_atom.mpr; rintro _ rfl; exact ⟨⟨rfl,.inr (.inl rfl)⟩,rfl⟩
  obtain ⟨_,u⟩ := t.progress Allocator.allFree a
  rw [blocking,branch_true (b := isParked) (x := state parked) (by rfl)] at u
  exact u

theorem blocking_client (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (Resource (pt (Value.loc j) old) batch) R)
      (loop waiting (blocking congested) ;; constVal (request n) ;; submit buffered j)
      (Sep (logged j n) R) :=
  (blocking_ok congested_ok).isolated buffered_ok j old n R

/-- No behavior of the scheduler can repair a fault on a parked row
of the actual two-input batch. -/
theorem parked_fault (k : Comp Loc) (Q : Ctx Loc) :
    let body := branch isParked (read (Value.bool true)) (poll k)
    ¬ Triple batch (loop waiting body) Q := by
  intro body t
  obtain ⟨_,u,_⟩ := t.run (fixed_sees Allocator.allFree _) two_jobs
  have bad : body (state parked) Allocator.allFree none := by
    unfold body
    rw [branch_true (b := isParked) (x := state parked) (by rfl)]
    exact (access_invalid (p := Value.bool true) (by simp)
      (fun w => (w,some w)) _ _ _).mpr rfl
  exact step_safe u (x := state parked) (a := Allocator.allFree)
    ⟨rfl,_,.inr rfl,rfl⟩ ⟨1,(approx_step (by rfl : waiting (state parked).1 = true) ..).mpr
      (.inl ⟨rfl,bad⟩)⟩

/-- Entering a scheduled state alone cannot replace progress at a timer.
This body preserves the invariant and always issues timer zero on start. -/
theorem stalled_timer (Q : Ctx Loc) :
    let c := branch (Loc := Loc) initial instant bottom
    Prog c ∧
    Triple (Upper (Atom fun v h => valid v h ∧ waiting v = true))
      (either c (ret id)) (Upper (Atom valid)) ∧
    Triple (AtRow (state start)) c (Lower (Upper (Atom scheduled))) ∧
    ¬ Triple batch (loop waiting c) Q := by
  intro c
  have start_step : c (state start) = instant (state start) :=
    branch_true (b := initial) rfl
  refine ⟨.branch _ instant_ok.program .bottom,preserves_iff_skip.mp ?_,?_,?_⟩
  · intro x hx _ a z u
    unfold c at u
    cases e : initial x.1
    · rw [branch_false e] at u
      exact u.elim
    · rw [branch_true e] at u
      -- A constant return keeps the input heap, which is empty by validity.
      exact ⟨(timer 0,x.2),u,hx.1,.inr (.inr (.inl ⟨0,rfl⟩))⟩
  · apply (instant_ok.schedule.weaken (fun _ h => h.2)).congr
    intro r m x hx
    have eq : x = state start := (m x).mp hx
    subst x; exact start_step.symm
  · intro t
    obtain ⟨y,u⟩ := t.progress Allocator.allFree one_batch
    obtain ⟨x,a,b⟩ := (loop_step (by rfl : waiting (state (Loc := Loc) start).1 = true) ..).mp u
    rw [start_step] at a
    have eq : x = state (timer 0) := Option.some.inj a
    subst x
    obtain ⟨_,g,_⟩ := (loop_step (by rfl : waiting (state (Loc := Loc) (timer 0)).1 = true) ..).mp b
    unfold c at g
    rw [branch_false (by rfl : initial (state (Loc := Loc) (timer 0)).1 = false)] at g
    exact g

end
end CSL.Queue
