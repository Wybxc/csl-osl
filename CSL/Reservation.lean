import CSL.ProbeBasis
import CSL.Offers

/-! A replacement problem with ordinary triples. Each allowed input
group has three rows: a live handle, a notice with a dangling handle,
and a request for a new reservation. Only the public first-order
interface is used to implement services and clients. -/
namespace CSL.HeapLang.Reservation
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {p : Loc} {n i : Nat}
  {a : Allocator Loc} {z : Option (Row Loc)}

def ticket (i : Nat) (p : Loc) : Value Loc := .pair (.int i) (.loc p)

/-- A common entrance. The two suppliers and the routing tables do
not occur in it. Each input group chooses one request number. -/
def batch (p : Loc) (n : Nat) : Cap Loc :=
  ⟨fun x => x = (ticket 0 p,Heap.cell p .unit) ∨
    x = (ticket 1 p,.emp) ∨ x = (ticket (n+2) p,.emp),_,.inl rfl⟩

/-- On the owned row forward any number. On the other two rows
issue only notices. Changing the number never changes the pointer. -/
def forward (notice : Nat → Nat) (x : Var) : Expr Loc :=
  [heap| if: Fst x = #0
      then {choices fun i : Nat => [heap| (#(i), Snd x)]}
      else {choices fun i : Nat => [heap| (#(notice i), Snd x)]}]

/-- The reference service reserves a cell for a new request.
The first argument to arith is a checked integer. Its computation
never has access to a pointer or to a heap. -/
def reserve (start : Nat) (route notice : Nat → Nat) (x : Var) : Expr Loc :=
  [heap| if: Fst x < #(start) then {forward notice x}
         else ({arith (fun i _ => route (i.toNat - start)) [heap| Fst x] [heap| #0]}, ref #())]

/-- Check for reuse only on request numbers in the range of route.
For every other input the client leaves the handle alone. -/
def check (route : Nat → Nat) (x : Var) : Expr Loc :=
  choices fun i : Nat =>
    [heap| if: Fst x = #(route i) then (Free (Snd x) ;; (ref #() = Snd x)) else #false]

theorem forward_run (notice : Nat → Nat) (j : Nat) (p : Loc) (h : Heap Loc)
    (a : Allocator Loc) (z) :
    fromInput (forward notice) (ticket j p,h) a z ↔
      ∃ i : Nat, z = some (ticket (if j = 0 then i else notice i) p,h) := by
  let x := ticket j p
  let each (u : Nat → Nat) := Raw.choices (Loc := Loc) fun i : Nat =>
    Raw.binary Value.pair (Raw.val (.int (u i))) (Raw.project false (Raw.val x))
  change (Raw.ifThenElse (Raw.equal (Raw.project true (Raw.val x)) (Raw.val (.int 0)))
    (each id) (each notice)).run (x,h) a z ↔ _
  by_cases d : j = 0 <;> simp [x,ticket,Raw.equal,d,each] <;> rfl

theorem reserve_run (start : Nat) (route notice : Nat → Nat) (j : Nat) (p : Loc) (h : Heap Loc)
    (a : Allocator Loc) (z) :
    fromInput (reserve start route notice) (ticket j p,h) a z ↔
      if j < start then fromInput (forward notice) (ticket j p,h) a z
      else ∃ q, a.offers h q ∧
        z = some (ticket (route (j-start)) q,h.put q (some .unit)) := by
  let x := ticket j p
  let each (u : Nat → Nat) := Raw.choices (Loc := Loc) fun i : Nat =>
    Raw.binary Value.pair (Raw.val (.int (u i))) (Raw.project false (Raw.val x))
  let left := Raw.ifThenElse (Raw.equal (Raw.project true (Raw.val x)) (Raw.val (.int 0)))
    (each id) (each notice)
  let f := fun i (_ : Int) => Value.int (Loc := Loc) (route (Int.toNat i - start))
  change (Raw.ifThenElse (Raw.intOp (fun i j => .bool (decide (i < j)))
    (Raw.project true (Raw.val x)) (Raw.val (.int start))) left
      (Raw.binary Value.pair (Raw.intOp f (Raw.project true (Raw.val x)) (Raw.val (.int 0)))
        (Raw.ref (Raw.val .unit)))).run (x,h) a z ↔ _
  have lt : ((j : Int) < ↑start) ↔ j < start := Int.ofNat_lt
  by_cases d : j < start
  · simp [x,ticket,lt,d]; rfl
  · simp [x,ticket,lt,d,f,Raw.binary,Raw.let_run,Raw.ref_val,seq,extend_apply,
      Outcome.bind_mem,alloc]
    constructor
    · rintro ⟨_,_,⟨q,o,rfl,rfl⟩,e⟩; exact ⟨q,o,e⟩
    · rintro ⟨q,o,e⟩; exact ⟨_,_,⟨q,o,rfl,rfl⟩,e⟩


private theorem check_branch (route : Nat → Nat) (j : Nat) (p : Loc) (i : Nat)
    (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| if: Fst x = #(route i)
      then (Free (Snd x) ;; (ref #() = Snd x)) else #false]) (ticket j p,h) a z ↔
       if j = route i then (CSL.free (.loc p) ;; alloc .unit ;;
         CSL.ret (fun v => .bool (decide (v = .loc p)))) (ticket j p,h) a z
       else z = some (.bool false,h) := by
  let x := ticket j p
  change (Raw.ifThenElse (Raw.equal (Raw.project true (Raw.val x)) (Raw.val (.int (route i))))
    (Raw.letIn (Raw.release (Raw.project false (Raw.val x))) fun _ =>
      Raw.equal (Raw.ref (Raw.val .unit)) (Raw.project false (Raw.val x)))
    (Raw.val (.bool false))).run (x,h) a z ↔ _
  have eq : ((j : Int) = ↑(route i)) ↔ j = route i := ⟨Int.ofNat.inj,congrArg Int.ofNat⟩
  by_cases d : j = route i
  · simp [x,ticket,Raw.equal,d,Raw.binary,Raw.let_run,Raw.free_val,Raw.ref_val,seq_assoc]
    rfl
  · simp [x,ticket,Raw.equal,eq,d]; rfl

theorem check_notice (route : Nat → Nat) (j : Nat) (p : Loc)
    (off : ∀ i, j ≠ route i) (a : Allocator Loc) (z) :
    fromInput (check route) (ticket j p,.emp) a z ↔ z = some (.bool false,.emp) := by
  unfold check
  rw [fromInput_choices]
  change (∃ i, _) ↔ _
  simp only [check_branch,off,ite_false]
  exact ⟨fun ⟨_,m⟩ => m,fun m => ⟨0,m⟩⟩

theorem check_owned (route : Nat → Nat) (j : Nat) (p : Loc)
    (a : Allocator Loc) (z) :
    fromInput (check route) (ticket j p,Heap.cell p .unit) a z ↔
      ∃ i, (if j = route i then ∃ q, a.offers .emp q ∧
        z = some (.bool (decide (q = p)),Heap.cell q .unit)
      else z = some (.bool false,Heap.cell p .unit)) := by
  have clear (z) : CSL.free (.loc p) (ticket j p,Heap.cell p .unit) a z ↔ z = some (.unit,.emp) := by
    rw [CSL.free,access_hit (Heap.get_cell p .unit)]
    simp [Heap.cell,Heap.put_same (Heap.get_emp p)]
  unfold check
  rw [fromInput_choices]; apply exists_congr; intro i
  dsimp only
  rw [check_branch route j p i]
  by_cases d : j = route i
  · rw [ite_eq_left d,ite_eq_left d,seq_assoc,seq_single _ clear]
    simp [seq,extend_apply,Outcome.bind_mem,alloc]
    have e (q : Loc) : decide (Value.loc q = .loc p) = decide (q = p) :=
      Bool.eq_iff_iff.mpr (by simp)
    constructor
    · rintro ⟨_,_,⟨q,o,rfl,rfl⟩,v⟩
      refine ⟨q,o,?_⟩
      rw [← e]; exact v
    · rintro ⟨q,o,v⟩
      rw [← e] at v; exact ⟨_,_,⟨q,o,rfl,rfl⟩,v⟩
  · simp [d]


variable {X : Collect Loc}

theorem on_batch (h : Sees X (batch p n)) (f : Comp Loc) (a : Allocator Loc) (z) :
    extend f X a z ↔
      (X a (some (ticket 0 p,Heap.cell p .unit)) ∧ f (ticket 0 p,Heap.cell p .unit) a z) ∨
      (X a (some (ticket 1 p,.emp)) ∧ f (ticket 1 p,.emp) a z) ∨
      (X a (some (ticket (n+2) p,.emp)) ∧ f (ticket (n+2) p,.emp) a z) := by
  rw [extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,b⟩|⟨x,m,v⟩)
    · exact (h.safe ⟨a,b⟩).elim
    rcases seen h m with rfl|rfl|rfl
    · exact .inl ⟨m,v⟩
    · exact .inr (.inl ⟨m,v⟩)
    · exact .inr (.inr ⟨m,v⟩)
  · rintro (⟨m,v⟩|⟨m,v⟩|⟨m,v⟩) <;> exact .inr ⟨_,m,v⟩

theorem forward_exits (notice : Nat → Nat) (h : Sees X (batch p n))
    (a : Allocator Loc) (z) :
    extend (fromInput (forward notice)) X a z ↔
      (X a (some (ticket 0 p,Heap.cell p .unit)) ∧ ∃ i, z = some (ticket i p,Heap.cell p .unit)) ∨
      ((X a (some (ticket 1 p,.emp)) ∨ X a (some (ticket (n+2) p,.emp))) ∧
        ∃ i, z = some (ticket (notice i) p,.emp)) := by
  rw [on_batch h]
  simp [forward_run,or_and_right]

theorem reserve_exits (route notice : Nat → Nat) (h : Sees X (batch p n))
    (a : Allocator Loc) (z) :
    extend (fromInput (reserve 2 route notice)) X a z ↔
      (X a (some (ticket 0 p,Heap.cell p .unit)) ∧ ∃ i, z = some (ticket i p,Heap.cell p .unit)) ∨
      (X a (some (ticket 1 p,.emp)) ∧ ∃ i, z = some (ticket (notice i) p,.emp)) ∨
      (X a (some (ticket (n+2) p,.emp)) ∧
        ∃ q, a.offers .emp q ∧ z = some (ticket (route n) q,Heap.cell q .unit)) := by
  rw [on_batch h]
  simp [reserve_run,forward_run,Heap.cell,show ¬ n+2 < 2 by omega]

theorem reserve_valid (route notice : Nat → Nat) (p : Loc) :
    Triple (fun r => ∃ n, r = batch p n) (fromInput (reserve 2 route notice)) (fun _ => True) := by
  rintro X ⟨_,h,n,rfl⟩
  obtain ⟨a,m⟩ := origin h (x := (ticket 0 p,Heap.cell p .unit)) (.inl rfl)
  have hit := (reserve_exits route notice h a _).mpr (.inl ⟨m,0,rfl⟩)
  refine ⟨⟨_,_,⟨a,hit⟩⟩,⟨?_,fun _ => Iff.rfl⟩,trivial⟩
  rintro ⟨b,t⟩
  rcases (reserve_exits route notice h b _).mp t with ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,_,e⟩ <;> cases e

theorem forward_valid (notice : Nat → Nat) (p : Loc) :
    Triple (fun r => ∃ n, r = batch p n) (fromInput (forward notice)) (fun _ => True) := by
  rintro X ⟨_,h,n,rfl⟩
  obtain ⟨a,m⟩ := origin h (x := (ticket 0 p,Heap.cell p .unit)) (.inl rfl)
  have hit := (forward_exits notice h a _).mpr (.inl ⟨m,0,rfl⟩)
  refine ⟨⟨_,_,⟨a,hit⟩⟩,⟨?_,fun _ => Iff.rfl⟩,trivial⟩
  rintro ⟨b,t⟩
  rcases (forward_exits notice h b _).mp t with ⟨_,_,e⟩|⟨_,_,e⟩ <;> cases e


variable {route notice : Nat → Nat}

private theorem check_ready (route : Nat → Nat) (i) (p : Loc) (a : Allocator Loc) :
    ¬ fromInput (check route) (ticket i p,Heap.cell p .unit) a none := by
  intro bad
  obtain ⟨_,m⟩ := (check_owned ..).mp bad
  split at m
  · obtain ⟨_,_,e⟩ := m; cases e
  · cases m

/-- A single ordinary hit is guaranteed for every legal incidence
of policies and input rows. The second allocation is made at exactly
the heap used for the request, under exactly the same policy. -/
theorem reserve_hit (dis : ∀ i j, notice i ≠ route j) (p : Loc) :
    Triple (fun r => ∃ n, r = batch p n) (fromInput (reserve 2 route notice) ;; fromInput (check route))
      (Lower (Upper (Atom (fun v _ => v = .bool true)))) := by
  rintro X ⟨_,h,n,rfl⟩
  rw [extend_seq]
  obtain ⟨_,m,_⟩ := reserve_valid route notice p X ⟨_,h,n,rfl⟩
  have safe : ¬ observe (extend (fromInput (check route))
      (extend (fromInput (reserve 2 route notice)) X)) none := by
    apply safe_extend m
    intro b x k
    rcases (reserve_exits route notice h b _).mp k with ⟨_,i,e⟩|⟨_,i,e⟩|⟨_,q,_,e⟩ <;>
      cases Option.some.inj e
    · exact check_ready _ _ _ _
    · rw [check_notice _ _ _ (dis i)]; simp
    · exact check_ready _ _ _ _
  obtain ⟨a,t⟩ := origin h (x := (ticket (n+2) p,.emp)) (.inr (.inr rfl))
  obtain ⟨q,r⟩ := a.ready .emp
  have o := (reserve_exits route notice h a _).mpr (.inr (.inr ⟨t,q,r,rfl⟩))
  have good : fromInput (check route) (ticket (route n) q,Heap.cell q .unit) a
      (some (.bool true,Heap.cell q .unit)) := by
    apply (check_owned ..).mpr
    refine ⟨n,?_⟩
    rw [ite_eq_left rfl]; exact ⟨q,r,by simp⟩
  have u := (step (c := fromInput (check route))).mpr ⟨_,o,good⟩
  refine ⟨⟨_,_,⟨a,u⟩⟩,⟨safe,fun _ => Iff.rfl⟩,lower_upper_atom.mpr ?_⟩
  exact ⟨_,⟨a,u⟩,rfl⟩

/-- The forwarding alternative is safe on the same inputs but can
miss every reuse. Its owned cells may predate the whole call. -/
theorem forward_misses (dis : ∀ i j, notice i ≠ route j) (p : Loc) :
    ¬ Triple (fun r => ∃ n, r = batch p n) (fromInput (forward notice) ;; fromInput (check route))
      (Lower (Upper (Atom (fun v _ => v = .bool true)))) := by
  obtain ⟨q,neq⟩ := InfiniteLoc.fresh [p]
  have ne : q ≠ p := by simpa using neq
  let a := prefer (Loc := Loc) (fun _ => q)
  let X := fixed a (batch p 0)
  have h := fixed_sees a (batch p 0)
  intro t
  obtain ⟨s,m,j⟩ := t X ⟨_,h,0,rfl⟩
  rw [extend_seq] at m
  obtain ⟨⟨v,g⟩,l,e⟩ := lower_upper_atom.mp j
  change v = .bool true at e
  subst v
  obtain ⟨b,y,o,u⟩ := (exit_iff m _).mp l
  rcases (forward_exits notice h b _).mp o with ⟨f,i,w⟩|⟨_,i,w⟩ <;> cases Option.some.inj w
  · obtain ⟨k,d⟩ := (check_owned ..).mp u
    split at d
    · obtain ⟨r,hp,eq⟩ := d
      have ba : b = a := f.1
      rw [ba] at hp
      have rq : r = q := (prefer_free (pick := fun _ => q) (Heap.get_emp q) _).mp hp
      simp [rq,ne] at eq
    · cases d
  · rw [check_notice _ _ _ (dis i)] at u
    cases u


theorem forward_check_valid (dis : ∀ i j, notice i ≠ route j) (p : Loc) :
    Triple (fun r => ∃ n, r = batch p n) (fromInput (forward notice) ;; fromInput (check route))
      (fun _ => True) := by
  rintro X ⟨_,h,n,rfl⟩
  rw [extend_seq]
  obtain ⟨_,m,_⟩ := forward_valid notice p X ⟨_,h,n,rfl⟩
  have safe : ¬ observe (extend (fromInput (check route))
      (extend (fromInput (forward notice)) X)) none := by
    apply safe_extend m
    intro b x k
    rcases (forward_exits notice h b _).mp k with ⟨_,i,e⟩|⟨_,i,e⟩ <;> cases Option.some.inj e
    · exact check_ready _ _ _ _
    · rw [check_notice _ _ _ (dis i)]; simp
  obtain ⟨a,t⟩ := origin h (x := (ticket 1 p,.emp)) (.inr (.inl rfl))
  have o := (forward_exits notice h a _).mpr (.inr ⟨.inl t,0,rfl⟩)
  have good := (check_notice route _ p (dis 0) a _).mpr rfl
  have u := (step (c := fromInput (check route))).mpr ⟨_,o,good⟩
  exact ⟨⟨_,_,⟨a,u⟩⟩,⟨safe,fun _ => Iff.rfl⟩,trivial⟩

end
end CSL.HeapLang.Reservation
