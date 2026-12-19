import CSL.Factor
import CSL.PublicPolicies

/-! A public experiment for repeated temporary allocations. Each step
frees its own cell before the next call. A returned location is a
dangling identity, never examined as an integer or dereferenced. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {a : Allocator Loc}
  {x : Row Loc} {ps : List Loc} {n : Nat}

private def takeOne (x : Var) : Expr Loc :=
  [heap| let: p := ref #() in Free p ;; (p,x)]

private theorem takeOne_eval (x : Row Loc) (a : Allocator Loc) (z) :
    fromInput takeOne x a z ↔ ∃ p, a.offers x.2 p ∧ z = some (.pair (.loc p) x.1,x.2) := by
  change (Raw.letIn (Raw.ref (Raw.val .unit)) fun p =>
    Raw.letIn (Raw.release (Raw.val p)) fun _ =>
      Raw.binary Value.pair (Raw.val p) (Raw.val x.1)).run x a z ↔ _
  simp only [Raw.binary_val,Raw.let_run,Raw.ref_val,Raw.free_val]
  exact alloc_free_eval .unit (fun p => .pair p x.1) x a z

/-- The list is stored in reverse acquisition order. At each visit
the heap and policy are the same, and addresses may repeat. -/
def borrow : Nat → Var → Expr Loc
  | 0, _ => unit
  | n+1, x => invoke takeOne (borrow n x)

def pointers : List Loc → Value Loc
  | [] => .unit
  | p :: ps => .pair (.loc p) (pointers ps)

omit [InfiniteLoc Loc] in
theorem pointers_inj {qs : List Loc} (e : pointers ps = pointers qs) : ps = qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [pointers]
  | cons p ps ih =>
    cases qs with
    | nil => simp [pointers] at e
    | cons q qs =>
      simp only [pointers,Value.pair.injEq,Value.loc.injEq] at e
      rw [e.1,ih e.2]

theorem borrow_eval (n : Nat) (x : Row Loc) (a : Allocator Loc) (z) :
    fromInput (borrow n) x a z ↔ ∃ ps : List Loc, ps.length = n ∧
      (∀ p ∈ ps, a.offers x.2 p) ∧ z = some (pointers ps,x.2) := by
  induction n generalizing z with
  | zero =>
    change z = some (.unit,x.2) ↔ _
    simp [pointers]
  | succ n ih =>
    rw [show borrow (Loc := Loc) (n+1) = fun v => invoke takeOne (borrow n v) from rfl,
      fromInput_invoke]
    constructor
    · intro m
      rcases (Outcome.bind_mem ..).mp m with ⟨_,bad⟩|⟨y,t,g⟩
      · obtain ⟨_,_,_,e⟩ := (ih _).mp bad; cases e
      obtain ⟨qs,l,b,e⟩ := (ih _).mp t
      cases Option.some.inj e
      obtain ⟨p,o,k⟩ := (takeOne_eval ..).mp g
      exact ⟨p :: qs,by simp [l],fun u i => (List.mem_cons.mp i).elim
        (fun d => d.symm ▸ o) (b u),k⟩
    · rintro ⟨(_|⟨p,ps⟩),l,b,e⟩
      · cases l
      have u := (ih _).mpr ⟨ps,Nat.succ.inj l,fun q i => b q (List.mem_cons_of_mem _ i),rfl⟩
      exact (Outcome.bind_mem ..).mpr (.inr ⟨_,u,(takeOne_eval ..).mpr
        ⟨p,b p List.mem_cons_self,e⟩⟩)

/-- Keep the request explicitly alongside the list. Only ordinary pair
construction is used, even when the input is itself a list of pointers. -/
theorem borrow_pair (n : Nat) (x : Row Loc) (a : Allocator Loc) (z) :
    fromInput (fun v => pair (var v) (borrow n v)) x a z ↔
      ∃ ps : List Loc, ps.length = n ∧ (∀ p ∈ ps, a.offers x.2 p) ∧
        z = some (.pair x.1 (pointers ps),x.2) := by
  rw [fromInput_pair]
  constructor
  · intro m
    rcases (Outcome.bind_mem ..).mp m with ⟨_,b⟩|⟨_,t,g⟩
    · obtain ⟨_,_,_,e⟩ := (borrow_eval ..).mp b; cases e
    obtain ⟨qs,l,s,e⟩ := (borrow_eval ..).mp t
    cases Option.some.inj e
    exact ⟨qs,l,s,g⟩
  · rintro ⟨qs,l,s,e⟩
    exact (Outcome.bind_mem ..).mpr (.inr ⟨_,(borrow_eval n x a _).mpr ⟨qs,l,s,rfl⟩,e⟩)

theorem borrow_read (X : Collect Loc) (x : Row Loc) (ps : List Loc) (l : ps.length = n) :
    observe (extend (fromInput fun v => pair (var v) (borrow n v)) X)
      (some (.pair x.1 (pointers ps),x.2)) ↔
      ∃ a, X a (some x) ∧ ∀ p ∈ ps, a.offers x.2 p := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨y,m,u⟩ := step.mp h
    obtain ⟨qs,_,k,e⟩ := (borrow_pair ..).mp u
    obtain ⟨v,t⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨w,d⟩ := Value.pair.inj v
    have j := Prod.ext w t
    cases j; cases pointers_inj d
    exact ⟨a,m,k⟩
  · rintro ⟨a,m,k⟩
    exact ⟨a,step.mpr ⟨x,m,(borrow_pair ..).mpr ⟨ps,l,k,rfl⟩⟩⟩

/-- Every shorter list can be padded with an existing offer. -/
private theorem pad (a : Allocator Loc) (h) (ps : List Loc) (l : ps.length ≤ n)
    (p : ∀ u ∈ ps, a.offers h u) :
    ∃ qs : List Loc, qs.length = n ∧ ps ⊆ qs ∧ ∀ q ∈ qs, a.offers h q := by
  obtain ⟨v,m⟩ := a.ready h
  refine ⟨ps ++ List.replicate (n-ps.length) v,by simp; omega,
    fun _ e => List.mem_append_left _ e,?_⟩
  intro q k
  rcases List.mem_append.mp k with b|b
  · exact p q b
  · rw [(List.mem_replicate.mp b).2]; exact m

/-- A bounded number of simultaneous offers at the original heap is a
semantic evidence bound per result. The actual number of allocations
in the program is unrestricted. The suffix is semantic. -/
theorem borrow_factor_iff (n : Nat) (c : Comp Loc) :
    (∀ x a z, c x a z → ∃ ps : List Loc, ps.length ≤ n ∧ (∀ p ∈ ps, a.offers x.2 p) ∧
      ∀ b, (∀ p ∈ ps, b.offers x.2 p) → c x b z) ↔
    ∃ g, Blind g ∧ c = fromInput (fun x => pair (var x) (borrow n x)) ;; g := by
  let f := fromInput (Loc := Loc) fun x => pair (var x) (borrow n x)
  have clear (x a) : ¬ f x a none := by
    intro k; obtain ⟨_,_,_,e⟩ := (borrow_pair ..).mp k; cases e
  constructor
  · intro cert
    apply factor_on_all.mp
    have sub {X Y : Collect Loc} (e : observe (extend f X) = observe (extend f Y)) (z) :
        observe (extend c X) z → observe (extend c Y) z := by
      rintro ⟨a,m⟩
      rcases (Outcome.bind_mem ..).mp m with ⟨rfl,b⟩|⟨x,t,u⟩
      · have h : observe (extend f Y) none := by
          rw [← e]; exact ⟨a,(Outcome.fault ..).mpr (.inl b)⟩
        obtain ⟨w,l⟩ := h
        rcases (Outcome.fault ..).mp l with k|⟨r,_,k⟩
        · exact ⟨w,(Outcome.fault ..).mpr (.inl k)⟩
        · exact (clear r w k).elim
      obtain ⟨ps,l,o,g⟩ := cert x a z u
      obtain ⟨qs,j,k,w⟩ := pad a x.2 ps l o
      have hit : observe (extend f X) (some (.pair x.1 (pointers qs),x.2)) :=
        (borrow_read X x qs j).mpr ⟨a,t,w⟩
      rw [e] at hit
      obtain ⟨b,v,h⟩ := (borrow_read Y x qs j).mp hit
      exact ⟨b,(Outcome.bind_mem ..).mpr (.inr ⟨x,v,g b (fun p i => h p (k i))⟩)⟩
    exact fun _ _ e => funext fun z => propext ⟨sub e z,sub e.symm z⟩
  · rintro ⟨g,d,rfl⟩ x a z m
    rcases (Outcome.bind_mem ..).mp m with ⟨_,b⟩|⟨y,t,u⟩
    · exact (clear x a b).elim
    obtain ⟨ps,l,o,e⟩ := (borrow_pair ..).mp t
    refine ⟨ps,Nat.le_of_eq l,o,?_⟩
    intro b h
    exact (Outcome.bind_mem ..).mpr (.inr
      ⟨y,(borrow_pair ..).mpr ⟨ps,l,h,e⟩,by rw [d y b a]; exact u⟩)

variable {D : Allocator Loc → Prop} {c : Comp Loc} {P Q : Ctx Loc}

/-- Any prescribed nonempty set of fresh choices can occur at a
specified heap. At every other heap leave all fresh identities free. -/
theorem policy_at (h : Heap Loc) (R : Loc → Prop) (m : ∃ p, R p)
    (clear : ∀ p, R p → h.get p = none) :
    ∃ a : Allocator Loc, (∀ p, a.offers h p ↔ R p) ∧
      (∀ k, k ≠ h → a.offers k = Allocator.allFree.offers k) := by
  classical
  let a : Allocator Loc := {
    offers := fun k => if k = h then R else fun p => k.get p = none
    ready := by
      intro k; split
      · exact m
      · exact k.fresh
    clear := by
      intro k p; split
      · subst k; exact clear p
      · exact id }
  exact ⟨a,fun p => by simp [a],fun _ d => ite_eq_right d⟩

/-- Reproduce any list of offers of length n+1 exactly as a set.
No restriction is placed on the same policy's behavior at other heaps. -/
theorem tests_of_initial
    (lists : ∀ h : Heap Loc, ∀ ps : List Loc, ps.length = n+1 →
      (∀ p ∈ ps, h.get p = none) → ∃ b, D b ∧ ∀ p, b.offers h p ↔ p ∈ ps)
    (factor : ∃ g, Blind g ∧ c = fromInput (fun x => pair (var x) (borrow (n+1) x)) ;; g)
    (t : Tests D P c Q) : Triple P c Q := by
  have cert := (borrow_factor_iff ..).mpr factor
  apply t.of_replay
  intro x a
  have matchList (ps : List Loc) (l : ps.length ≤ n+1) (u : ∀ p ∈ ps, a.offers x.2 p) :
      ∃ b, (D b ∧ ∀ p, b.offers x.2 p → a.offers x.2 p) ∧ ∀ p ∈ ps, b.offers x.2 p := by
    obtain ⟨qs,j,k,o⟩ := pad a x.2 ps l u
    obtain ⟨b,d,h⟩ := lists x.2 qs j (fun p m => a.clear (o p m))
    exact ⟨b,⟨d,fun p m => o p ((h p).mp m)⟩,fun p m => (h p).mpr (k m)⟩
  obtain ⟨b,d,_⟩ := matchList [] (by simp) (by simp)
  let B : Group (Allocator Loc) := ⟨fun v => D v ∧ ∀ p, v.offers x.2 p → a.offers x.2 p,b,d⟩
  refine ⟨B,fun _ e => e.1,?_⟩
  intro _ z
  constructor
  · intro k
    obtain ⟨ps,l,g,r⟩ := cert x a z k
    obtain ⟨v,h,q⟩ := matchList _ l g
    exact ⟨v,h,r v q⟩
  · rintro ⟨v,m,k⟩
    obtain ⟨ps,_,g,r⟩ := cert x v z k
    exact r a (fun p i => m.2 p (g p i))

/-- One public program already makes each of those local requirements
necessary. It suffices to test its ordinary contracts. -/
theorem borrow_tests_iff (n : Nat) :
    let f := fromInput (Loc := Loc) fun x => pair (var x) (borrow (n+1) x)
    (∀ P Q, Tests D P f Q → Triple P f Q) ↔
    ∀ h : Heap Loc, ∀ ps : List Loc, ps.length = n+1 →
      (∀ p ∈ ps, h.get p = none) → ∃ b, D b ∧ ∀ p, b.offers h p ↔ p ∈ ps := by
  intro f
  constructor
  · intro all h ps l fresh
    have ne : ∃ p, p ∈ ps := by
      cases ps with
      | nil => cases l
      | cons p _ => exact ⟨p,List.mem_cons_self⟩
    obtain ⟨a,atH,_⟩ := policy_at h (fun p => p ∈ ps) ne fresh
    let x : Row Loc := (.unit,h)
    have single {b : Allocator Loc} {q} (m : b.offers h q) :
        f x b (some (.pair .unit (pointers (List.replicate (n+1) q)),h)) := by
      refine (borrow_pair ..).mpr ⟨_,List.length_replicate,?_,rfl⟩
      intro w u; rw [(List.mem_replicate.mp u).2]; exact m
    have live (b) (_ : D b) : ¬ f x b none ∧ ∃ y, f x b (some y) := by
      obtain ⟨q,u⟩ := b.ready h
      refine ⟨?_,_,single u⟩
      intro e; obtain ⟨_,_,_,j⟩ := (borrow_pair ..).mp e; cases j
    have target : f x a (some (.pair .unit (pointers ps),h)) :=
      (borrow_pair ..).mpr ⟨ps,l,fun p u => (atH p).mpr u,rfl⟩
    obtain ⟨b,d,k,sub⟩ := Tests.cover all live target
    obtain ⟨qs,_,o,e⟩ := (borrow_pair ..).mp k
    have u := pointers_inj (Value.pair.inj (Prod.mk.inj (Option.some.inj e)).1).2
    subst qs
    refine ⟨b,d,fun p => ⟨?_,o p⟩⟩
    intro m
    obtain ⟨rs,_,g,j⟩ := (borrow_pair ..).mp (sub _ (single m))
    have e' := pointers_inj (Value.pair.inj (Prod.mk.inj (Option.some.inj j)).1).2
    subst rs
    exact (atH p).mp (g p (by simp))
  · intro lists _ _ t
    apply tests_of_initial lists _ t
    refine ⟨CSL.ret id,fun _ _ _ => rfl,?_⟩
    funext x; change f x = (f x >>= pure); rw [bind_pure]

end
end CSL.HeapLang
