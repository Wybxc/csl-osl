import CSL.Queue
import CSL.ReceiptCases

/-! Successful infinite loop with no uniform finite unfolding, and
independent checks of the two live-witness requirements. -/
namespace CSL.Queue
noncomputable section
open Receipt

def instant : Comp Word := constVal (timer 0)
def delay : Comp Word :=
  Scratch.run Space.unit Space.unit (fun p _ => timer p.number)
def park : Comp Word := constVal parked
def congested : Comp Word := either park delay

theorem scheduled_ok {k : Comp Word} (h : Prog k)
    (t : Triple (AtRow (state start)) k (Upper (Atom scheduled))) : Planner k := by
  refine ⟨h,t.weaken ?_⟩
  intro r e; obtain ⟨x,hx⟩ := r.live
  exact ⟨upper_atom.mpr (fun _ u => .inr (upper_atom.mp e u)),
    lower_upper_atom.mpr ⟨x,hx,upper_atom.mp e hx⟩⟩

theorem instant_ok : Planner instant :=
  scheduled_ok (.constVal _) ((Triple.const _ _).eachOut ⟨0,rfl⟩)

theorem delay_ok : Planner delay :=
  scheduled_ok (Scratch.program ..) (Scratch.contract _ _ _ _ (fun p => ⟨p.val.number,rfl⟩))

theorem park_bound : Triple (AtRow (state start)) park (Upper (Atom allowed)) :=
  (Triple.const _ _).eachOut (.inl rfl)

theorem congested_ok : Planner congested := by
  refine ⟨.either (.constVal _) delay_ok.program,
    (park_bound.either delay_ok.schedule).weaken ?_⟩
  intro _ e
  obtain ⟨s,t,rfl,l,r,d⟩ := plus_iff.mp e
  obtain ⟨x,hx,w⟩ := lower_upper_atom.mp d
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨x,.inr hx,w⟩⟩
  rintro _ (h|h)
  · exact upper_atom.mp l h
  · exact upper_atom.mp r h

theorem one_batch : batch (Group.one (state start)) := by
  refine ⟨upper_atom.mpr ?_,lower_atRow.mpr rfl⟩
  rintro _ rfl; exact .inl rfl

def jobs := (Group.one (state start)).union (Group.one (state parked))

theorem two_jobs : batch jobs := by
  refine ⟨upper_atom.mpr ?_,lower_atRow.mpr (.inl rfl)⟩
  rintro _ (rfl|rfl)
  · exact .inl rfl
  · exact .inr rfl

theorem starts_with_ledger (j : Addr) (old : Word) :
    Resource (pt j.val old) batch (jobs.image (fun x => attach x (Heap.cell j old))) := by
  rw [pt_loc]
  refine resource_fixed.mpr ⟨jobs,two_jobs,?_,rfl⟩
  rintro _ (rfl|rfl) <;> exact Heap.emp_disj _

theorem two_libraries (j : Addr) (old : Word) (n : Nat) :
    Triple (Resource (pt j.val old) batch) (dispatch congested buffered j n) (logged j n) :=
  congested_ok.client buffered_ok j old n

theorem actual_batch (j : Addr) (old : Word) (n : Nat) (a : Allocator Word) :
    ∃ r, Sees (extend (dispatch congested buffered j n)
      (fixed a (jobs.image (fun x => attach x (Heap.cell j old))))) r ∧ logged j n r :=
  (two_libraries j old n).run (fixed_sees a _) (starts_with_ledger j old)

/-- One deterministic offer sets a delay of precisely n ticks. -/
def chooseDelay (n : Nat) := prefer (fun _ => loc n)

theorem delay_at (n : Nat) (z) :
    delay (state start) (chooseDelay n) z ↔ z = some (state (timer n)) := by
  rw [delay,Scratch.eval]
  have h : ∀ p, (chooseDelay n).offers Heap.emp p ↔ p = loc n :=
    prefer_free (pick := fun _ => loc n) (h := Heap.emp) rfl
  simp [state,h,loc]

theorem delay_fuel (n m : Nat) (z) :
    approx waiting (poll delay) m (state start) (chooseDelay n) z ↔
      n + 3 ≤ m ∧ z = some (state ready) := by
  cases m with
  | zero => simp [approx,bottom]
  | succ m =>
    rw [initial_step]
    simp only [delay_at,reduceCtorEq,and_false,false_or,Option.some.injEq,exists_eq_left,
      timer_iff]
    exact and_congr (by omega) Iff.rfl

/-- No fixed finite unrolling can establish even a nonempty exit from
the singleton start, regardless of how weak the postcondition is. -/
theorem no_uniform_fuel (m : Nat) (Q : Ctx Word) :
    ¬ Triple batch (approx waiting (poll delay) m) Q := by
  intro t
  obtain ⟨y,h⟩ := t.progress (chooseDelay m) one_batch
  have bad := ((delay_fuel ..).mp h).1
  omega

theorem no_start (k : Comp Word) (Q : Ctx Word) :
    ¬ Triple (Upper (Atom entryTest)) (waitFor k) Q := by
  intro t
  have p : Upper (Atom entryTest) (Group.one (state parked)) := by
    apply upper_atom.mpr; rintro _ rfl; exact .inr rfl
  obtain ⟨y,h⟩ := t.progress Allocator.allFree p
  exact parked_forever _ _ _ h

theorem park_empty (m : Nat) (a : Allocator Word) (z) :
    ¬ approx waiting (poll park) m (state start) a z := by
  cases m with
  | zero => exact fun h => h
  | succ m =>
    rw [initial_step]
    rintro (⟨_,bad⟩ | ⟨y,u,w⟩)
    · change none = some _ at bad; contradiction
    · have e : y = state parked := Option.some.inj u
      subst y; exact parked_empty _ _ _ _ w

theorem no_schedule (Q : Ctx Word) : ¬ Triple batch (waitFor park) Q := by
  intro t
  obtain ⟨y,m,h⟩ := t.progress Allocator.allFree one_batch
  exact park_empty _ _ _ h

theorem safety_without_progress :
    Prog (waitFor park) ∧ BoundedBy batch (waitFor park) (exitTest valid waiting) ∧
      ¬ Triple batch (waitFor park) (Upper (Atom (exitTest valid waiting))) :=
  ⟨(.branch initial (.constVal _) (.ret tick) : Prog (poll park)).loop waiting,
    (preserve_of_bound park_bound).bound valid_batch,no_schedule _⟩

/-- No individual normal return is implied by the successful group call:
a parked row contributes no result, while this actual two-row group works. -/
theorem collective_not_pointwise (a : Allocator Word) :
    (∃ r, Sees (extend (waitFor congested) (fixed a jobs)) r ∧ AtRow (state ready) r) ∧
    (∀ z, ¬ waitFor congested (state parked) a z) :=
  ⟨congested_ok.wait.run (fixed_sees a _) two_jobs,parked_forever congested a⟩

/-- The body itself may block forever, even before a second iteration. -/
def blocking (k : Comp Word) := branch (fun v => v == parked) bottom (poll k)

theorem blocking_ok {k : Comp Word} (h : Planner k) : Poller (blocking k) := by
  apply h.poller.replace_parked .bottom
  have t : Triple (AtRow (state parked)) (ret id) (Upper (Atom valid)) := by
    apply (Triple.identity _).weaken
    intro r p; apply upper_atom.mpr; intro x hx
    have eq : x = state parked := (p x).mp hx
    subst x; exact ⟨rfl,by intro e; contradiction⟩
  exact t.either_iff_bound.mpr (by intro _ _ _ _ _ _ u; exact u.elim)

theorem blocking_no_step (k : Comp Word) (Q : Ctx Word) :
    ¬ Triple (Upper (Atom fun v h => valid v h ∧ waiting v = true)) (blocking k) Q := by
  intro t
  have a : Upper (Atom fun v h => valid v h ∧ waiting v = true)
      (Group.one (state parked)) := by
    apply upper_atom.mpr; rintro _ rfl; exact ⟨⟨rfl,by intro e; contradiction⟩,rfl⟩
  obtain ⟨_,u⟩ := t.progress Allocator.allFree a
  rw [blocking,branch_true (b := fun v => v == parked) (x := state parked) (by rfl)] at u
  exact u

theorem blocking_client (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (Resource (pt j.val old) batch) R)
      (loop waiting (blocking congested) ;; constVal (request n) ;; submit buffered j)
      (Sep (logged j n) R) :=
  (blocking_ok congested_ok).isolated buffered_ok j old n R

/-- No behavior of the scheduler can repair a fault on a parked row
of the actual two-input batch. -/
theorem parked_fault (k : Comp Word) (Q : Ctx Word) :
    let body := branch (fun v => v == parked) (read (bit true)) (poll k)
    ¬ Triple batch (loop waiting body) Q := by
  intro body t
  obtain ⟨_,u,_⟩ := t.run (fixed_sees Allocator.allFree _) two_jobs
  have bad : body (state parked) Allocator.allFree none := by
    unfold body
    rw [branch_true (b := fun v => v == parked) (x := state parked) (by rfl)]
    exact (access_invalid (p := bit true) (by change true ≠ false; decide)
      (fun w => (w,some w)) _ _ _).mpr rfl
  exact step_safe u (x := state parked) (a := Allocator.allFree)
    ⟨rfl,_,.inr rfl,rfl⟩ ⟨1,(approx_step (by rfl : waiting (state parked).1 = true) ..).mpr
      (.inl ⟨rfl,bad⟩)⟩

/-- Entering a scheduled state alone cannot replace progress at a timer.
This body preserves the invariant and always issues timer zero on start. -/
theorem stalled_timer (Q : Ctx Word) :
    let c := branch initial instant bottom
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
      exact ⟨(timer 0,x.2),u,hx.1,by intro bad; contradiction⟩
  · apply (instant_ok.schedule.weaken (fun _ h => h.2)).congr
    intro r m x hx
    have eq : x = state start := (m x).mp hx
    subst x; exact start_step.symm
  · intro t
    obtain ⟨y,u⟩ := t.progress Allocator.allFree one_batch
    obtain ⟨x,a,b⟩ := (loop_step (by rfl : waiting (state start).1 = true) ..).mp u
    rw [start_step] at a
    have eq : x = state (timer 0) := Option.some.inj a
    subst x
    obtain ⟨_,g,_⟩ := (loop_step (by rfl : waiting (state (timer 0)).1 = true) ..).mp b
    unfold c at g
    rw [branch_false (by rfl : initial (state (timer 0)).1 = false)] at g
    exact g

end
end CSL.Queue
