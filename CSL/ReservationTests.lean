import CSL.Reservation

/-! A lower bound for ordinary sequential replacement. The input
assertion stays fixed throughout. Every reference and candidate
satisfies it and is safe and collectively live. -/
namespace CSL.HeapLang.Reservation
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {p : Loc} {n i : Nat}
  {X : Collect Loc} {c : Comp Loc} {Q : Ctx Loc} {route notice : Nat → Nat}

/-- Complete the policy on the empty heap without changing its
behavior on any heap containing p. A client safe on empty resources
cannot detect this change at a row owning p. -/
theorem reserve_policy (p : Loc) (v : Value Loc) (b : Allocator Loc)
    (prog : Prog c) (safe : ∀ d, ¬ c (v,.emp) d none) :
    ∃ a : Allocator Loc, (∀ q, a.offers .emp q ↔ q = p) ∧
      c (v,Heap.cell p .unit) a = c (v,Heap.cell p .unit) b := by
  let a : Allocator Loc := {
    offers := fun h => if h = .emp then fun u => u = p else b.offers h
    ready := by intro h; split; exact ⟨p,rfl⟩; exact b.ready h
    clear := by intro h q; split; next e => rw [e]; exact fun _ => rfl
                next => exact fun m => b.clear m }
  let f := Heap.cell p .unit
  have different (h : Heap Loc) : h.join f ≠ .emp := by
    intro e
    have g := (Heap.join_none h f p).mp (by rw [e]; rfl)
    simp [f] at g
  have eq : a.down f = b.down f := by
    apply Allocator.eq_of_incl <;> intro h q m <;>
      simp only [Allocator.down,a,different,ite_false] at m ⊢ <;> exact m
  refine ⟨a,fun q => by simp [a],?_⟩
  have u := prog.local_map a (v,.emp) f (Heap.emp_disj _) (safe _)
  have w := prog.local_map b (v,.emp) f (Heap.emp_disj _) (safe _)
  rw [eq] at u
  simpa [attach,f] using u.trans w.symm

/-- Give each of the three distinct rows its own nonempty set of
policies, retaining all incidences supplied to the construction. -/
private theorem assemble (p : Loc) (i : Nat) (Y N R : Allocator Loc → Prop)
    (hy' : ∃ b, Y b) (hx' : ∃ b, N b) (hw' : ∃ b, R b) :
    ∃ Z, Sees Z (batch p i) ∧ ∀ b,
      (Z b (some (ticket 0 p,Heap.cell p .unit)) ↔ Y b) ∧
      (Z b (some (ticket 1 p,.emp)) ↔ N b) ∧
      (Z b (some (ticket (i+2) p,.emp)) ↔ R b) := by
  let y := (ticket 0 p,Heap.cell p .unit)
  let x : Row Loc := (ticket 1 p,Heap.emp)
  let w : Nat → Row Loc := fun j => (ticket (j+2) p,Heap.emp)
  let Z : Collect Loc := fun b z =>
    (Y b ∧ z = some y) ∨
    (N b ∧ z = some x) ∨
    (R b ∧ z = some (w i))
  have valid : Sees Z (batch p i) := by
    constructor
    · rintro ⟨_,⟨_,d⟩|⟨_,d⟩|⟨_,d⟩⟩ <;> cases d
    · intro t
      constructor
      · rintro ⟨_,⟨_,d⟩|⟨_,d⟩|⟨_,d⟩⟩
        · exact .inl (Option.some.inj d)
        · exact .inr (.inl (Option.some.inj d))
        · exact .inr (.inr (Option.some.inj d))
      · rintro (rfl|rfl|rfl)
        · obtain ⟨b,k⟩ := hy'
          exact ⟨b,.inl ⟨k,rfl⟩⟩
        · obtain ⟨b,k⟩ := hx'
          exact ⟨b,.inr (.inl ⟨k,rfl⟩)⟩
        · obtain ⟨b,k⟩ := hw'
          exact ⟨b,.inr (.inr ⟨k,rfl⟩)⟩
  refine ⟨Z,valid,?_⟩
  have yx : y ≠ x := by intro e; cases Value.int.inj (Value.pair.inj (Prod.mk.inj e).1).1
  have yw : y ≠ w i := by
    intro e
    have d : (0 : Nat) = i+2 := Int.ofNat.inj (Value.int.inj (Value.pair.inj (Prod.mk.inj e).1).1)
    omega
  have xw : x ≠ w i := by
    intro e
    have d : (1 : Nat) = i+2 := Int.ofNat.inj (Value.int.inj (Value.pair.inj (Prod.mk.inj e).1).1)
    omega
  intro b
  have hy : Z b (some y) ↔ Y b := by simp [Z,yx,yw]
  have hx : Z b (some x) ↔ N b := by simp [Z,yx.symm,xw]
  have hw : Z b (some (w i)) ↔ R b := by simp [Z,yw.symm,xw.symm]
  exact ⟨hy,hx,hw⟩

/-- Replace the request by one fixed number. Preserve every actual
source of the two forwarded input rows. In particular this does not
resample the policies of the candidate. -/
private theorem reroute (route notice : Nat → Nat) (i : Nat) (h : Sees X (batch p n))
    (a : Allocator Loc) (one : ∀ q, a.offers .emp q ↔ q = p) :
    ∃ Z, Sees Z (batch p i) ∧ ∀ b z, extend (fromInput (reserve 2 route notice)) Z b z ↔
      extend (fromInput (forward notice)) X b z ∨
      (b = a ∧ z = some (ticket (route i) p,Heap.cell p .unit)) := by
  obtain ⟨b0,m⟩ := origin h (x := (ticket 1 p,.emp)) (.inr (.inl rfl))
  obtain ⟨Z,valid,rename⟩ := assemble p i
    (fun b => X b (some (ticket 0 p,Heap.cell p .unit)))
    (fun b => X b (some (ticket 1 p,.emp)) ∨ X b (some (ticket (n+2) p,.emp)))
    (fun b => b = a) (origin h (.inl rfl)) ⟨b0,.inl m⟩ ⟨a,rfl⟩
  refine ⟨Z,valid,?_⟩
  intro b z
  obtain ⟨hy,hx,hw⟩ := rename b
  rw [reserve_exits route notice valid,forward_exits notice h,hy,hx,hw,or_assoc]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply and_congr_right
  rintro rfl
  simp [one]


/-- If even one reservable number can be handled on an empty heap,
all contracts with this client transfer to the forwarder. -/
theorem transfer (prog : Prog c) (i : Nat)
    (safe : ∀ d, ¬ c (ticket (route i) p,.emp) d none)
    (t : Triple (fun r => ∃ n, r = batch p n) (fromInput (reserve 2 route notice) ;; c) Q) :
    Triple (fun r => ∃ n, r = batch p n) (fromInput (forward notice) ;; c) Q := by
  rintro X ⟨_,h,n,rfl⟩
  obtain ⟨b,m⟩ := origin h (x := (ticket 0 p,Heap.cell p .unit)) (.inl rfl)
  obtain ⟨a,one,eq⟩ := reserve_policy p _ b prog safe
  obtain ⟨Z,valid,exits⟩ := reroute route notice i h a one
  let reference := extend (fromInput (reserve 2 route notice)) Z
  let candidate := extend (fromInput (forward notice)) X
  have present : candidate b (some (ticket (route i) p,Heap.cell p .unit)) :=
    (forward_exits notice h b _).mpr (.inl ⟨m,_,rfl⟩)
  have same : observe (extend c reference) = observe (extend c candidate) := by
    funext z; apply propext
    constructor
    · rintro ⟨d,u⟩
      rcases (Outcome.bind_mem ..).mp u with ⟨e,t⟩|⟨x,t,v⟩
      · have g : candidate d none := ((exits d none).mp t).resolve_right (by simp)
        exact ⟨d,(Outcome.bind_mem ..).mpr (.inl ⟨e,g⟩)⟩
      rcases (exits d _).mp t with l|⟨rfl,e⟩
      · exact ⟨d,(Outcome.bind_mem ..).mpr (.inr ⟨x,l,v⟩)⟩
      cases Option.some.inj e
      rw [eq] at v
      exact ⟨b,(Outcome.bind_mem ..).mpr (.inr ⟨_,present,v⟩)⟩
    · rintro ⟨d,u⟩
      rcases (Outcome.bind_mem ..).mp u with ⟨e,t⟩|⟨x,t,v⟩
      · exact ⟨d,(Outcome.bind_mem ..).mpr (.inl ⟨e,(exits d _).mpr (.inl t)⟩)⟩
      · exact ⟨d,(Outcome.bind_mem ..).mpr (.inr ⟨x,(exits d _).mpr (.inl t),v⟩)⟩
  have u := t Z ⟨_,valid,i,rfl⟩
  rw [extend_seq] at u ⊢
  rw [← same]; exact u

/-- On notice numbers any fault at an empty source contradicts the
reference contract, since that source can be chosen at the second row. -/
theorem notice_safe
    (t : Triple (fun r => ∃ n, r = batch p n) (fromInput (reserve 2 route notice) ;; c) Q)
    (i : Nat) (a : Allocator Loc) : ¬ c (ticket (notice i) p,.emp) a none := by
  have h := fixed_sees a (batch p 0)
  obtain ⟨_,v,_⟩ := t _ ⟨_,h,0,rfl⟩
  rw [extend_seq] at v
  exact step_safe v ((reserve_exits route notice h a _).mpr
    (.inr (.inl ⟨⟨rfl,_,.inr (.inl rfl),rfl⟩,i,rfl⟩)))

/-- Changing only the request index preserves every source attached
to every row. -/
private theorem renumber (h : Sees X (batch p n)) (j : Nat) :
    ∃ Z, Sees Z (batch p j) ∧ ∀ a,
      (Z a (some (ticket 0 p,Heap.cell p .unit)) ↔ X a (some (ticket 0 p,Heap.cell p .unit))) ∧
      (Z a (some (ticket 1 p,.emp)) ↔ X a (some (ticket 1 p,.emp))) ∧
      (Z a (some (ticket (j+2) p,.emp)) ↔ X a (some (ticket (n+2) p,.emp))) :=
  assemble p j _ _ _ (origin h (.inl rfl)) (origin h (.inr (.inl rfl)))
    (origin h (.inr (.inr rfl)))

/-- Changing the threshold to three handles request zero by forwarding.
Request n+1 faithfully replays request n of the original service.
The alternative concerns whole entrances, not a branchwise choice. -/
theorem shifted (p : Loc) (route notice : Nat → Nat) (c : Comp Loc) (Q : Ctx Loc) :
    let P := fun r => ∃ n, r = batch p n
    Triple P (fromInput (reserve 3 route notice) ;; c) Q ↔
      Triple P (fromInput (reserve 2 route notice) ;; c) Q ∧
      Triple P (fromInput (forward notice) ;; c) Q := by
  intro P
  have next {m : Nat} {Y Z : Collect Loc} (h : Sees Y (batch p m))
      (v : Sees Z (batch p (m+1))) (e : ∀ a,
        (Z a (some (ticket 0 p,Heap.cell p .unit)) ↔ Y a (some (ticket 0 p,Heap.cell p .unit))) ∧
        (Z a (some (ticket 1 p,.emp)) ↔ Y a (some (ticket 1 p,.emp))) ∧
        (Z a (some (ticket (m+1+2) p,.emp)) ↔ Y a (some (ticket (m+2) p,.emp)))) :
      extend (fromInput (reserve 3 route notice)) Z =
        extend (fromInput (reserve 2 route notice)) Y := by
    funext a z
    obtain ⟨g,k,t⟩ := e a
    apply propext
    rw [on_batch v,on_batch h,g,k,t]
    simp [reserve_run,show ¬m+1+2 < 3 by omega,show ¬m+2 < 2 by omega]
  have initial {m : Nat} {Y Z : Collect Loc} (h : Sees Y (batch p m))
      (v : Sees Z (batch p 0)) (e : ∀ a,
        (Z a (some (ticket 0 p,Heap.cell p .unit)) ↔ Y a (some (ticket 0 p,Heap.cell p .unit))) ∧
        (Z a (some (ticket 1 p,.emp)) ↔ Y a (some (ticket 1 p,.emp))) ∧
        (Z a (some (ticket (0+2) p,.emp)) ↔ Y a (some (ticket (m+2) p,.emp)))) :
      extend (fromInput (reserve 3 route notice)) Z =
        extend (fromInput (forward notice)) Y := by
    funext a z
    obtain ⟨g,k,t⟩ := e a
    apply propext
    rw [on_batch v,on_batch h,g,k,t]
    simp [reserve_run,forward_run]
  constructor
  · intro t; constructor
    · rintro X ⟨_,h,n,rfl⟩
      obtain ⟨Z,v,e⟩ := renumber h (n+1)
      have u := t Z ⟨_,v,n+1,rfl⟩
      rw [extend_seq,next h v e,← extend_seq] at u; exact u
    · rintro X ⟨_,h,n,rfl⟩
      obtain ⟨Z,v,e⟩ := renumber h 0
      have u := t Z ⟨_,v,0,rfl⟩
      rw [extend_seq,initial h v e,← extend_seq] at u; exact u
  · rintro ⟨t,s⟩ Z ⟨_,v,n,rfl⟩
    cases n with
    | zero =>
      rw [extend_seq,initial v v (fun _ => ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩),← extend_seq]
      exact s Z ⟨_,v,0,rfl⟩
    | succ n =>
      obtain ⟨Y,h,e⟩ := renumber v n
      rw [extend_seq,next h v (fun a =>
        ⟨(e a).1.symm,(e a).2.1.symm,(e a).2.2.symm⟩),← extend_seq]
      exact t Y ⟨_,h,n,rfl⟩

/-- The two services have identical ordinary postcondition theories
at the fixed entrance. An identity client cannot see the difference. -/
theorem same_single (p : Loc) (route notice : Nat → Nat) (Q : Ctx Loc) :
    let P := fun r => ∃ n, r = batch p n
    Triple P (fromInput (reserve 2 route notice)) Q ↔
      Triple P (fromInput (reserve 3 route notice)) Q := by
  intro P
  have unit (k : Comp Loc) : (k ;; CSL.ret id) = k := by
    funext x; change (k x >>= pure) = k x; rw [bind_pure]
  have h := shifted p route notice (CSL.ret id) Q
  simp only [unit] at h
  rw [h]
  refine ⟨fun t => ⟨t,?_⟩,fun t => t.1⟩
  have v := transfer (route := route) (notice := notice) (p := p)
    (Q := Q) (.ret id) 0 (by intro d e; cases e)
  simp only [unit] at v
  exact v t

/-- The hit is not provable through a single ordinary public cut,
even allowing all intermediate group predicates. -/
theorem reservation_no_cut (dis : ∀ i j, notice i ≠ route j) (p : Loc) :
    ¬ HasCut (fun r => ∃ n, r = batch p n) (fromInput (reserve 2 route notice))
      (fromInput (check route)) (Lower (Upper (Atom (fun v _ => v = .bool true)))) := by
  rintro ⟨M,f,k⟩
  have t := ((same_single p route notice M).mp f).bind k
  exact forward_misses dis p (((shifted ..).mp t).2)

/-- Every subset of the naturals is forced as the failure pattern of
a distinguishing test, even with the same ordinary three-row entrance.
The witness client only demands the possibility of returning true. -/
theorem necessary_clients (p : Loc) (U : Nat → Prop) :
    let P := fun r => ∃ n, r = batch p n
    let R := Lower (Upper (Atom (Loc := Loc) (fun v _ => v = .bool true)))
    ∃ f g k : Var → Expr Loc, Triple P (fromInput f) (fun _ => True) ∧
      (∀ Q, Triple P (fromInput f) Q ↔ Triple P (fromInput g) Q) ∧
      (∀ (c : Comp Loc) Q, Triple P (fromInput g ;; c) Q → Triple P (fromInput f ;; c) Q) ∧
      Triple P (fromInput f ;; fromInput k) R ∧
      Triple P (fromInput g ;; fromInput k) (fun _ => True) ∧
      ¬ Triple P (fromInput g ;; fromInput k) R ∧
      ∀ c, Prog c → ∀ Q, Triple P (fromInput f ;; c) Q →
        ¬ Triple P (fromInput g ;; c) Q →
        ∀ i, (∃ a, c (ticket (i+2) p,.emp) a none) ↔ U i := by
  intro P R
  let route := fun i => if U i then i+2 else 1
  let notice := fun i => if U i then 0 else i+2
  have dis (i j) : notice i ≠ route j := by
    unfold notice route
    split <;> split <;> first | omega | skip
    next a b =>
      intro e
      have h : i = j := by omega
      exact a (h.symm ▸ b)
  have yes := reserve_hit dis p
  refine ⟨reserve 2 route notice,reserve 3 route notice,check route,reserve_valid route notice p,
    same_single p route notice,fun c Q t => ((shifted p route notice c Q).mp t).1,yes,
    (shifted ..).mpr ⟨yes.weaken (fun _ _ => trivial),forward_check_valid dis p⟩,
    fun t => forward_misses dis p ((shifted ..).mp t).2,?_⟩
  intro c prog Q yes no i
  constructor
  · rintro ⟨a,t⟩
    apply Classical.byContradiction
    intro m
    have e : notice i = i+2 := ite_eq_right m
    rw [← e] at t
    exact notice_safe yes i a t
  · intro m
    apply Classical.byContradiction; intro bad
    apply no
    apply (shifted ..).mpr
    refine ⟨yes,?_⟩
    apply transfer prog i _ yes
    have e : route i = i+2 := ite_eq_left m
    rw [e]
    exact fun a hit => bad ⟨a,hit⟩


/-- The reference and candidate are public, the test family may even
use arbitrary generated programs. The postcondition for each test
is unrestricted. -/
theorem uniform_lower {I : Type} (p : Loc) (tests : I → Comp Loc)
    (gen : ∀ i, Prog (tests i))
    (full : let P := fun r => ∃ n, r = batch p n
      ∀ f g : Var → Expr Loc, Triple P (fromInput f) (fun _ => True) →
        (∀ Q, Triple P (fromInput f) Q ↔ Triple P (fromInput g) Q) →
        (∀ j Q, Triple P (fromInput f ;; tests j) Q ↔ Triple P (fromInput g ;; tests j) Q) →
        ∀ k : Var → Expr Loc, Triple P (fromInput f ;; fromInput k)
          (Lower (Upper (Atom (fun v _ => v = .bool true)))) →
          Triple P (fromInput g ;; fromInput k) (Lower (Upper (Atom (fun v _ => v = .bool true))))) :
    ∀ U : Nat → Prop, ∃ j, ∀ i, (∃ a, tests j (ticket (i+2) p,.emp) a none) ↔ U i := by
  intro U
  obtain ⟨f,g,k,v,w,back,yes,_,no,force⟩ := necessary_clients p U
  apply Classical.byContradiction; intro absent
  apply no
  apply full f g v w _ k yes
  intro j Q
  refine ⟨?_,back _ _⟩
  intro ok
  exact Classical.byContradiction fun fail => absent ⟨j,force _ (gen j) Q ok fail⟩

end
end CSL.HeapLang.Reservation
