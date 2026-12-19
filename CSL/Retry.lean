import CSL.QueueCases
import CSL.Requery

/-! Retry after a negative answer. Every reply is a Boolean and the
question leaves the empty heap empty. We compare a bounded two-call
contract with the public loop and with the value-carrying iterator. -/
namespace CSL.Queue
noncomputable section
open HeapLang Requery Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- The library sees unit on entry and false on a retry. It tests
address reuse, possibly reversing the question on later attempts. -/
def retry (flip : Bool) (x : Var) : Expr Loc :=
  [heap| if: x = #() then {probe} = #true else {probe} = {bool (!flip)}]

theorem retry_call (i : Bool) (x : Row Loc) :
    fromInput (retry i) x = query (if initial x.1 then false else i) x := by
  obtain ⟨v,h⟩ := x
  let p := probe (Loc := Loc) |>.eval 1 (fun _ => v)
  change (Raw.ifThenElse (Raw.equal (Raw.val v) (Raw.val .unit))
    (Raw.equal p (Raw.val (.bool true))) (Raw.equal p (Raw.val (.bool (!i))))).run
      (v,h) = query (if initial v then false else i) (v,h)
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  have eq : decide (v = .unit) = initial v := by cases v <;> simp [initial]
  rw [eq]
  cases initial v <;> rfl

/-- All public single-call contracts agree, even for groups containing
both an initial request and a retry. -/
theorem retry_same (P Q : Ctx Loc) (i j : Bool) :
    Triple P (fromInput (retry i)) Q ↔ Triple P (fromInput (retry j)) Q := by
  have sim (i j : Bool) : Replay (fromInput (retry (Loc := Loc) i)) (fromInput (retry j)) := by
    intro x a
    rw [retry_call,retry_call]
    exact query_replay _ _ x a
  exact ⟨fun t => t.replay (sim j i),fun t => t.replay (sim i j)⟩

/-- Client code. The second question is asked only after a negative reply. -/
def twiceAtMost (k : Var → Expr Loc) : Expr Loc :=
  [heap| if: {invoke k unit} then #true else {invoke k (bool false)}]

def awaitReply (k : Var → Expr Loc) : Expr Loc :=
  [heap| if: {invoke k unit} then #true else
    ((while: (if: {invoke k (bool false)} then #false else #true) do #()) ;; #true)]


def reply : Value Loc → HProp Loc := fun v h => ∃ b, (v,h) = state (.bool b)

theorem retry_total (i : Bool) :
    Triple (Upper (Atom entryTest)) (fromInput (retry (Loc := Loc) i)) (Upper (Atom reply)) := by
  rw [triple_upper_atom_iff]
  have emp' (x : Row Loc) (m : row entryTest x) : x.2 = Heap.emp := by
    change x = state start ∨ x = state parked at m
    rcases m with rfl|rfl <;> rfl
  constructor
  · intro r hr x hx a z u
    rw [retry_call,query_eval] at u
    obtain ⟨b,_,e⟩ := u
    exact ⟨_,e,_,Prod.ext rfl (emp' x (upper_atom.mp hr hx))⟩
  · intro r hr
    obtain ⟨x,hx⟩ := r.live
    refine ⟨x,hx,fun a => ?_⟩
    obtain ⟨b,w⟩ := reuse_live a x.2
    rw [retry_call]
    exact ⟨_,(query_eval ..).mpr ⟨b,w,rfl⟩,_,Prod.ext rfl (emp' x (upper_atom.mp hr hx))⟩

variable {c : Comp Loc}

/-- The extra false answer is a proof device for a purely safety
contract. A real attempt may have no result. -/
theorem reply_bound :
    Triple (Upper (Atom entryTest)) (either c (constVal parked)) (Upper (Atom reply)) ↔
      BoundedBy (Upper (Atom entryTest)) c reply := by
  apply Triple.either_iff_bound
  apply Triple.ret
  intro r p; apply upper_atom.mpr
  rintro _ ⟨x,m,rfl⟩
  have e : x = state start ∨ x = state parked := upper_atom.mp p m
  rcases e with rfl|rfl <;> exact ⟨false,rfl⟩

private theorem at_entry (h : BoundedBy (Upper (Atom entryTest)) c reply)
    {v : Value Loc} (e : v = start ∨ v = parked) (a : Allocator Loc) (z)
    (u : c (state v) a z) : ∃ b, z = some (state (.bool b)) := by
  have m : Upper (Atom entryTest) (Group.one (state v)) := by
    apply upper_atom.mpr; rintro _ rfl
    exact e.imp (congrArg state) (congrArg state)
  obtain ⟨y,rfl,b,g⟩ := h m (x := state v) rfl a z u
  exact ⟨b,congrArg some g⟩

private theorem pair_eval (h : BoundedBy (Upper (Atom entryTest)) c reply)
    (a : Allocator Loc) (z) :
    (c ;; branch waiting c (ret id)) (state start) a z ↔
      (c (state start) a (some (state ready)) ∧ z = some (state ready)) ∨
      (c (state start) a (some (state parked)) ∧ c (state parked) a z) := by
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,bad⟩|⟨y,t,u⟩)
    · obtain ⟨_,e⟩ := at_entry h (.inl rfl) a _ bad; contradiction
    obtain ⟨b,e⟩ := at_entry h (.inl rfl) a _ t
    cases Option.some.inj e
    cases b
    · exact .inr ⟨t,u⟩
    · exact .inl ⟨t,u⟩
  · rintro (⟨t,u⟩|⟨t,u⟩) <;> exact .inr ⟨_,t,u⟩


private theorem pair_safe (h : BoundedBy (Upper (Atom entryTest)) c reply) (a : Allocator Loc) :
    ¬ (c ;; branch waiting c (ret id)) (state start) a none := by
  rw [pair_eval h]
  rintro (⟨_,e⟩|⟨_,bad⟩)
  · contradiction
  · obtain ⟨_,e⟩ := at_entry h (.inr rfl) a _ bad; contradiction

/-- With only the two possible replies, waiting after false has just
one continuing state. Every finite success from there can be shortened. -/
private theorem first_success (h : BoundedBy (Upper (Atom entryTest)) c reply)
    (a : Allocator Loc) (m : Nat) {y : Row Loc}
    (u : approx waiting c m (state parked) a (some y)) :
    c (state parked) a (some (state ready)) := by
  induction m with
  | zero => exact False.elim u
  | succ m ih =>
    rcases (approx_step (by rfl : waiting (state (Loc := Loc) parked).1 = true) ..).mp u with
      ⟨e,_⟩ | ⟨w,t,g⟩
    · contradiction
    obtain ⟨b,e⟩ := at_entry h (.inr rfl) a _ t
    cases Option.some.inj e
    cases b
    · exact ih g
    · exact t

/-- In this protocol the two-call test is necessary as well as sufficient.
The singleton start is an allowed batch. Parked rows alone need not exit. -/
theorem retry_iff
    (safety : Triple (Upper (Atom entryTest)) (either c (constVal parked)) (Upper (Atom reply))) :
    Triple batch (loop waiting c) (AtRow (state ready)) ↔
      Triple (AtRow (state start)) (c ;; branch waiting c (ret id)) (Lower (AtRow (state ready))) := by
  have h := reply_bound.mp safety
  constructor
  · intro t
    apply lower_point_iff.mpr; intro a
    refine ⟨pair_safe h a,(pair_eval h ..).mpr ?_⟩
    obtain ⟨y,g⟩ := t.progress a one_batch
    obtain ⟨w,u,m,v⟩ := (loop_step (by rfl : waiting (state (Loc := Loc) start).1 = true) a y).mp g
    obtain ⟨b,e⟩ := at_entry h (.inl rfl) a _ u
    cases Option.some.inj e
    cases b
    · exact .inr ⟨u,first_success h a m v⟩
    · exact .inl ⟨u,rfl⟩
  · intro move
    let p : Value Loc → HProp Loc := fun v f => entryTest v f ∨ (v,f) = state ready
    have keep : Preserves p waiting c := by
      intro x m on' a z u
      change (x = state start ∨ x = state parked) ∨ x = state ready at m
      have ans : ∃ b, z = some (state (.bool b)) := by
        rcases m with (rfl|rfl)|rfl
        · exact at_entry h (.inl rfl) a z u
        · exact at_entry h (.inr rfl) a z u
        · contradiction
      obtain ⟨b,e⟩ := ans
      refine ⟨_,e,?_⟩
      cases b
      · exact .inl (.inr rfl)
      · exact .inr rfl
    have init : batch ⊢ᶜ Upper (Atom p) := fun _ u =>
      upper_atom.mpr (fun _ m => .inl (upper_atom.mp u.1 m))
    have live : Triple batch (loop waiting c) (Upper (Atom (exitTest p waiting))) := by
      apply Triple.while_two (W := AtRow (state start)) init (preserves_iff_skip.mp keep)
      · exact fun _ m => .inr m.2
      · apply move.consequence (fun _ m => m.1)
        exact fun _ u => lower_upper_atom.mpr ⟨_,lower_atRow.mp u,rfl⟩
    apply live.only
    rintro x ⟨e,g⟩
    change (x = state start ∨ x = state parked) ∨ x = state ready at e
    rcases e with (rfl|rfl)|rfl <;> first | rfl | contradiction


variable {k : Var → Expr Loc}

private theorem spin_eval (t : Raw.Expr Loc) (a : Allocator Loc)
    (safe : ∀ z, t.run (state start) a z → ∃ b, z = some (state (.bool b))) (z) :
    (Raw.letIn (Raw.whileDo
      (Raw.ifThenElse t (Raw.val (.bool false)) (Raw.val (.bool true))) (Raw.val .unit))
      (fun _ => Raw.val (.bool true))).run (state start) a z ↔
      t.run (state start) a (some (state ready)) ∧ z = some (state ready) := by
  let cond := Raw.ifThenElse t (Raw.val (.bool false)) (Raw.val (.bool true))
  have guard (w) : cond.run (state start) a w ↔
      (t.run (state start) a (some (state ready)) ∧ w = some (state parked)) ∨
      (t.run (state start) a (some (state parked)) ∧ w = some (state ready)) :=
    Raw.if_cases _ _ safe w
  have ok (w) (e : cond.run (state start) a w) : ∃ b, w = some (state (.bool b)) := by
    rcases (guard w).mp e with ⟨_,u⟩|⟨_,u⟩
    · exact ⟨false,u⟩
    · exact ⟨true,u⟩
  have fin (w) : (Raw.whileDo cond (Raw.val .unit)).run (state start) a w ↔
      t.run (state start) a (some (state ready)) ∧ w = some (state start) := by
    rw [Raw.while_skip ok,guard]
    simp [state,parked,ready,start]
  rw [Raw.seq_run,seq,extend_apply,Outcome.bind_mem]
  change (_ ∧ (Raw.whileDo cond (Raw.val .unit)).run (state start) a none) ∨
    (∃ y, (Raw.whileDo cond (Raw.val .unit)).run (state start) a (some y) ∧
      z = some (.bool true,y.2)) ↔ _
  constructor
  · rintro (⟨_,bad⟩|⟨y,u,w⟩)
    · exact absurd ((fin _).mp bad).2 (by simp)
    obtain ⟨g,e⟩ := (fin _).mp u
    cases Option.some.inj e
    exact ⟨g,w⟩
  · rintro ⟨g,w⟩
    exact .inr ⟨_,(fin _).mpr ⟨g,rfl⟩,w⟩

/-- The public conditional and loop have exactly the success relation of
the two-call experiment. The matching suspended state needs no heap cell. -/
theorem surface_eval (h : BoundedBy (Upper (Atom entryTest)) (fromInput k) reply)
    (a : Allocator Loc) (z) :
    ((twiceAtMost k).run (state start) a z ↔
      (fromInput k ;; branch waiting (fromInput k) (ret id)) (state start) a z) ∧
    ((awaitReply k).run (state start) a z ↔
      (twiceAtMost k).run (state start) a (some (state ready)) ∧ z = some (state ready)) := by
  let q := (invoke k unit).eval 0 (fun _ => .unit)
  let t := (invoke k (bool false)).eval 0 (fun _ => .unit)
  have fst : q.run (state start) a = fromInput k (state start) a := by
    change (invoke k unit).run (state start) a = _
    rw [invoke_run,seq]
    change (pure (state start) >>= fromInput k) a = _
    rw [pure_bind]
  have snd : t.run (state start) a = fromInput k (state parked) a := by
    change (invoke k (bool false)).run (state start) a = _
    rw [invoke_run,seq]
    change (pure (state parked) >>= fromInput k) a = _
    rw [pure_bind]
  have qs (w) (m : q.run (state start) a w) : ∃ b, w = some (state (.bool b)) :=
    at_entry h (.inl rfl) a w (fst ▸ m)
  have ts (w) (m : t.run (state start) a w) : ∃ b, w = some (state (.bool b)) :=
    at_entry h (.inr rfl) a w (snd ▸ m)
  have pair (w) : (twiceAtMost k).run (state start) a w ↔
      (q.run (state start) a (some (state ready)) ∧ w = some (state ready)) ∨
      (q.run (state start) a (some (state parked)) ∧ t.run (state start) a w) :=
    Raw.if_cases (Raw.val (.bool true)) t qs w
  constructor
  · rw [pair,pair_eval h,fst,snd]
  · let tail := Raw.letIn (Raw.whileDo
      (Raw.ifThenElse t (Raw.val (.bool false)) (Raw.val (.bool true))) (Raw.val .unit))
      (fun _ => Raw.val (.bool true))
    change (Raw.ifThenElse q (Raw.val (.bool true)) tail).run _ _ _ ↔ _
    rw [Raw.if_cases _ _ qs,pair]
    unfold tail
    rw [spin_eval t a ts]
    change (_ ∧ z = some (state ready)) ∨ _ ↔ _
    simp only [and_true,or_and_right,and_assoc]
    rfl


/-- The short test, the effectful surface loop and the batch protocol
all express the same progress requirement under a single safety bound. -/
theorem await_iff (safety : Triple (Upper (Atom entryTest))
    (either (fromInput k) (constVal parked)) (Upper (Atom reply))) :
    Triple (AtRow (state start)) (awaitReply k).run (AtRow (state ready)) ↔
      Triple (AtRow (state start)) (twiceAtMost k).run (Lower (AtRow (state ready))) := by
  have h := reply_bound.mp safety
  rw [lower_point_iff]
  constructor
  · intro t a
    obtain ⟨y,u⟩ := t.progress a (x := state start) (fun _ => Iff.rfl)
    exact ⟨fun bad => pair_safe h a ((surface_eval h a _).1.mp bad),
      ((surface_eval h a _).2.mp u).1⟩
  · intro t
    apply Triple.point
    intro a z
    rw [(surface_eval h a z).2,and_iff_right (t a).2]

theorem await_batch (safety : Triple (Upper (Atom entryTest))
    (either (fromInput k) (constVal parked)) (Upper (Atom reply))) :
    Triple (AtRow (state start)) (awaitReply k).run (AtRow (state ready)) ↔
      Triple batch (loop waiting (fromInput k)) (AtRow (state ready)) := by
  rw [await_iff safety,retry_iff safety,lower_point_iff,lower_point_iff]
  exact forall_congr' fun a => and_congr (not_congr (surface_eval (reply_bound.mp safety) a _).1)
    (surface_eval (reply_bound.mp safety) a _).1

theorem retry_safe (i : Bool) :
    Triple (Upper (Atom entryTest)) (either (fromInput (retry (Loc := Loc) i)) (constVal parked))
      (Upper (Atom reply)) :=
  reply_bound.mpr (triple_upper_atom_iff.mp (retry_total i)).1

/-- On the unsuccessful first path the very same reuse experiment is
still available, on the same heap. It gives a successful second answer. -/
theorem retry_pair_ready :
    Triple (AtRow (state start)) (twiceAtMost (retry (Loc := Loc) true)).run
      (Lower (AtRow (state ready))) := by
  have h := reply_bound.mp (retry_safe (Loc := Loc) true)
  apply lower_point_iff.mpr; intro a
  rw [(surface_eval h a _).1,(surface_eval h a _).1]
  refine ⟨pair_safe h a,(pair_eval h ..).mpr ?_⟩
  obtain ⟨b,u⟩ := reuse_live a Heap.emp
  cases b
  · right
    rw [retry_call,retry_call]
    exact ⟨(query_eval ..).mpr ⟨false,u,rfl⟩,(query_eval ..).mpr ⟨false,u,rfl⟩⟩
  · left
    rw [retry_call]
    exact ⟨(query_eval ..).mpr ⟨true,u,rfl⟩,rfl⟩

theorem retry_wait :
    Triple (AtRow (state start)) (awaitReply (retry (Loc := Loc) true)).run
      (AtRow (state ready)) :=
  (await_iff (retry_safe true)).mpr retry_pair_ready


/-- Repeating the same question can stall forever although every
individual call is productive. No fault is needed for this separation. -/
theorem retry_stalls :
    ∃ a : Allocator Loc, ∀ z, ¬ (awaitReply (retry false)).run (state start) a z := by
  obtain ⟨a,u⟩ := realize (Loc := Loc) Heap.emp false
  have h := reply_bound.mp (retry_safe (Loc := Loc) false)
  refine ⟨a,fun z => ?_⟩
  rw [(surface_eval h a z).2,(surface_eval h a _).1,pair_eval h]
  have no (v : Value Loc) : ¬ fromInput (retry false) (state v) a (some (state ready)) := by
    rw [retry_call,query_eval]
    rintro ⟨b,t,e⟩
    have g := (u _).mp t
    cases p : initial v <;> simp [p,g,ready,state] at e
  rintro ⟨(⟨t,_⟩|⟨_,t⟩),_⟩ <;> exact no _ t

theorem retry_fails (Q : Ctx Loc) :
    ¬ Triple (AtRow (state start)) (awaitReply (retry false)).run Q := by
  intro t
  obtain ⟨a,u⟩ := retry_stalls (Loc := Loc)
  obtain ⟨_,h⟩ := t.progress a (x := state start) (fun _ => Iff.rfl)
  exact u _ h

/-- Even a test on the entire collection of one-call triples cannot
characterize this client, including when each library is total on entry. -/
theorem no_one_call_test (D : (Ctx Loc → Ctx Loc → Prop) → Prop) :
    ¬ ∀ k : Var → Expr Loc, Triple (Upper (Atom entryTest)) (fromInput k) (Upper (Atom reply)) →
      (D (fun P Q => Triple P (fromInput k) Q) ↔
        Triple (AtRow (state start)) (awaitReply k).run (AtRow (state ready))) := by
  intro complete
  have yes := (complete _ (retry_total true)).mpr retry_wait
  have eq : (fun P Q : Ctx Loc => Triple P (fromInput (retry true)) Q) =
      (fun P Q => Triple P (fromInput (retry false)) Q) :=
    funext fun P => funext fun Q => propext (retry_same P Q true false)
  rw [eq] at yes
  exact retry_fails _ ((complete _ (retry_total false)).mp yes)

open Receipt

/-- Await permission and register the saved request. Both library calls
are lexical, with the caller's ledger pointer kept outside the calls. -/
def enroll (k s : Var → Expr Loc) (j : Loc) : Comp Loc :=
  withParam (fun p x => [heap| {awaitReply k} ;;
    let: out := {invoke s (var x)} in p <- (x,Snd out) ;; !p]) (.loc j)

theorem enroll_code (k s : Var → Expr Loc) (j : Loc) (x : Row Loc) :
    enroll k s j x = ((awaitReply k).run ;; (constVal x.1 ;; client s j)) x := by
  have tail : (constVal x.1 ;; client s j) = fun y => client s j (x.1,y.2) := by
    funext y
    change (pure (x.1,y.2) >>= client s j) = _
    rw [pure_bind]
  rw [tail]
  rfl

theorem enroll_isolated {s : Var → Expr Loc}
    (safe : Triple (Upper (Atom entryTest))
      (either (fromInput k) (constVal parked)) (Upper (Atom reply)))
    (live : Triple (AtRow (state start)) (twiceAtMost k).run (Lower (AtRow (state ready))))
    (u : Service (fromInput s)) (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R) (enroll k s j) (Sep (logged j n) R) := by
  have wait : Triple (AtRow (state (request n))) (awaitReply k).run (AtRow (state ready)) := by
    apply ((Triple.const (state (request n)) start).bind ((await_iff safe).mpr live)).congr
    intro _ _ x _
    change (pure (start,x.2) >>= (awaitReply k).run) = _
    rw [pure_bind]; exact Expr.closed _ _ _ _
  have first := wait.frame_row (awaitReply k).program (Heap.emp_disj (Heap.cell j old))
  simp only [attach,state,Heap.emp_join] at first
  have finish : Triple (AtRow (before j old n)) (client s j) (logged j n) := by
    rw [client_eq]
    exact u.client j old n
  have all : Triple (AtRow (before j old n)) (enroll k s j) (logged j n) := by
    apply (first.bind ((Triple.const _ (request n)).bind finish)).congr
    intro _ h x m
    have e : x = before j old n := (h x).mp m
    subst x
    exact (enroll_code k s j _).symm
  exact all.independent (withParam_prog _ _) (tight_atom _) R


/-- A joint progress guarantee does not exclude two negative replies. -/
theorem retry_can_miss :
    (twiceAtMost (retry (Loc := Loc) true)).run (state start) .allFree
      (some (state parked)) := by
  have h := reply_bound.mp (retry_safe (Loc := Loc) true)
  rw [(surface_eval h _ _).1,pair_eval h]
  right
  rw [retry_call,retry_call]
  exact ⟨(query_eval ..).mpr ⟨false,reuse_all _ _,rfl⟩,
    (query_eval ..).mpr ⟨true,reuse_all _ _,rfl⟩⟩

theorem enroll_buffered (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R)
      (enroll (retry true) (fun _ => choose (choices (fun m => issue m true))
        (choices (fun m => issue m false))) j) (Sep (logged j n) R) := by
  apply enroll_isolated (retry_safe true) retry_pair_ready
  rw [buffered_code]
  exact buffered_ok

end
end CSL.Queue
