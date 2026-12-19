import CSL.PolicyTests

/-! A table of offers can mention heaps that no continuation can
reach. Altering the policy there is invisible even to the larger
class of programs used in the locality proof, also on faulty runs. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {a b : Allocator Loc} {c : Comp Loc}
  {x : Row Loc} {D : Allocator Loc → Prop}

/-- Agreement on any invariant closed under actual updates and allocations
suffices. No safety assumption, even for the accesses in the suffix. -/
theorem Prog.on_heaps (d : Prog c) (I : Heap Loc → Prop)
    (update : ∀ ⦃h p⦄, I h → h.get p ≠ none → ∀ v, I (h.put p v))
    (fresh : ∀ ⦃h p⦄, I h → a.offers h p → ∀ w, I (h.put p (some w)))
    (agree : ∀ ⦃h⦄, I h → a.offers h = b.offers h) (start : I x.2) :
    c x a = c x b ∧ ∀ y, c x a (some y) → I y.2 := by
  have access_ok (x : Row Loc) (p : Value Loc) op (h : I x.2) :
      access p op x a = access p op x b ∧ ∀ y, access p op x a (some y) → I y.2 := by
    refine ⟨rfl,?_⟩
    intro y e
    by_cases addr : ∃ q, p = .loc q
    · obtain ⟨q,rfl⟩ := addr
      cases u : x.2.get q with
      | none => cases (access_missing u op x.1 a _).mp e
      | some v =>
        cases Option.some.inj ((access_hit u op x.1 a _).mp e)
        exact update h (by rw [u]; simp) _
    · cases (access_invalid addr op x a _).mp e
  induction d generalizing x with
  | bottom => exact ⟨rfl,fun _ e => e.elim⟩
  | ret => exact ⟨rfl,fun y e => by cases Option.some.inj e; exact start⟩
  | alloc w =>
    constructor
    · funext z; simp only [CSL.alloc,agree start]
    · rintro _ ⟨p,o,e⟩; cases Option.some.inj e
      exact fresh start o w
  | read | write | free => exact access_ok x _ _ start
  | input _ ih => exact ih x.1 start
  | choice _ ih =>
    constructor
    · funext z; apply propext; apply exists_congr; intro i; rw [(ih i start).1]
    · rintro y ⟨i,e⟩; exact (ih i start).2 y e
  | seq _ _ l r =>
    obtain ⟨e,m⟩ := l start
    constructor
    · funext z; apply propext
      simp only [CSL.seq,extend_apply,Outcome.bind_mem,← e]
      refine or_congr Iff.rfl (exists_congr fun y => and_congr_right fun g => ?_)
      rw [(r (m y g)).1]
    · intro y k
      obtain ⟨u,v,w⟩ := seq_normal.mp k
      exact (r (m u v)).2 y w

/-- For a fixed entrance, a location that is never offered and not
owned stays unowned. The code may still know its identity. -/
theorem Prog.unvisited (d : Prog c) {p : Loc} (m : x.2.get p = none)
    (miss : ∀ h, ¬ a.offers h p)
    (agree : ∀ h, h.get p = none → a.offers h = b.offers h) :
    c x a = c x b := by
  refine (d.on_heaps (fun h => h.get p = none) ?_ ?_ (fun h => agree h) m).1
  · intro h q e k w
    exact (Heap.get_other h w (show p ≠ q by rintro rfl; exact k e)).trans e
  · intro h q e o w
    exact (Heap.get_other h _ (show p ≠ q by rintro rfl; exact miss h o)).trans e

/-- A sufficient condition for a test family: choose a common substitute
for each source, allowing the choice to depend on its heap. -/
theorem Tests.substitute {E : Allocator Loc → Prop}
    (rep : ∀ (x : Row Loc) a, E a → ∃ b, D b ∧ ∀ k, Prog k → k x a = k x b)
    (pr : Prog c) {P Q} (t : Tests D P c Q) : Tests E P c Q := by
  rintro X useD ⟨r,h,p⟩
  let Y : Collect Loc := fun b z => D b ∧ ∃ x a, z = some x ∧ X a (some x) ∧ c x a = c x b
  have seenY : Sees Y r := by
    refine ⟨?_,?_⟩
    · rintro ⟨_,_,_,_,e,_⟩; contradiction
    intro x
    constructor
    · rintro ⟨_,_,_,_,e,k,_⟩; cases Option.some.inj e; exact seen h k
    · intro l
      obtain ⟨a,m⟩ := origin h l
      obtain ⟨b,g,s⟩ := rep x a (useD m)
      exact ⟨b,g,x,a,rfl,m,s c pr⟩
  have e : observe (extend c X) = observe (extend c Y) := by
    funext z; apply propext
    constructor
    · rintro ⟨a,u⟩
      rcases (Outcome.bind_mem ..).mp u with ⟨_,bad⟩|⟨x,m,n⟩
      · exact (h.safe ⟨a,bad⟩).elim
      obtain ⟨b,l,g⟩ := rep x a (useD m)
      exact ⟨b,(Outcome.bind_mem ..).mpr (.inr
        ⟨x,⟨l,x,a,rfl,m,g c pr⟩,by rw [← g c pr]; exact n⟩)⟩
    · rintro ⟨b,u⟩
      rcases (Outcome.bind_mem ..).mp u with ⟨_,bad⟩|⟨_,⟨_,x,a,j,m,e⟩,k⟩
      · exact (seenY.safe ⟨b,bad⟩).elim
      cases Option.some.inj j
      exact ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨_,m,by rw [e]; exact k⟩)⟩
  rw [e]
  exact t Y (fun _ _ n => n.1) ⟨_,seenY,p⟩

private theorem fresh_from (r : Nat → Loc) (sep : ∀ i j, i < j → r i ≠ r j)
    (h : Heap Loc) : ∃ i, h.get (r i) = none := by
  obtain ⟨xs,u⟩ := h.finite
  suffices ∃ n, ∀ i, n ≤ i → r i ∉ xs by
    obtain ⟨n,m⟩ := this
    exact ⟨n,u _ (m n (Nat.le_refl n))⟩
  clear u
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨n,v⟩ := ih
    by_cases e : ∃ j, r j = p
    · obtain ⟨j,rfl⟩ := e
      exact ⟨n+j+1,fun i k => fun m => (List.mem_cons.mp m).elim
        (fun eq => sep j i (by omega) eq.symm) (v i (by omega))⟩
    · exact ⟨n,fun i k m => (List.mem_cons.mp m).elim (fun t => e ⟨i,t⟩) (v i k)⟩

/-- The replacement may depend on the entry heap, but works for every
suffix at that entry. It is itself single-valued. -/
theorem unvisited_single (Loc : Type) [InfiniteLoc Loc] :
    ∃ a : Allocator Loc, a.Single ∧ ∀ x : Row Loc,
      ∃ b, Allocator.Single b ∧ b ≠ a ∧ ∀ k, Prog k → k x a = k x b := by
  obtain ⟨r,_,sep⟩ := InfiniteLoc.distinct ([] : List Loc)
  let s : Allocator Loc := {
    offers := fun h p => h.get p = none ∧ ∃ i, p = r (2*i)
    clear := fun _ _ m => m.1
    ready := by
      intro h
      obtain ⟨i,k⟩ := fresh_from (fun j => r (2*j)) (fun _ _ e => sep _ _ (by omega)) h
      exact ⟨_,k,i,rfl⟩ }
  obtain ⟨a,one,sub⟩ := s.select
  refine ⟨a,one,?_⟩
  intro x
  obtain ⟨i,m⟩ := fresh_from (fun j => r (2*j+1)) (fun _ _ e => sep _ _ (by omega)) x.2
  let p := r (2*i+1)
  have never (h) : ¬ a.offers h p := by
    intro k
    obtain ⟨j,e⟩ := (sub k).2
    change r (2*i+1) = r (2*j) at e
    rcases Nat.lt_or_ge i j with l|l
    · exact sep _ _ (by omega) e
    · exact sep _ _ (by omega) e.symm
  let u := Heap.cell p .unit
  obtain ⟨w,o⟩ := a.ready u
  obtain ⟨q,f⟩ := (u.put w (some .unit)).fresh
  have ne : q ≠ w := by rintro rfl; simp at f
  have free : u.get q = none := (Heap.get_other _ _ ne).symm.trans f
  let b : Allocator Loc := {
    offers := fun h l => (h = u ∧ l = q) ∨ (h ≠ u ∧ a.offers h l)
    ready := by
      intro h
      by_cases e : h = u
      · exact ⟨q,.inl ⟨e,rfl⟩⟩
      obtain ⟨l,g⟩ := a.ready h
      exact ⟨l,.inr ⟨e,g⟩⟩
    clear := by
      rintro h l (⟨rfl,rfl⟩|⟨_,k⟩)
      · exact free
      · exact a.clear k }
  refine ⟨b,?_,?_,?_⟩
  · rintro h l j (⟨e,rfl⟩|⟨e,t⟩) (⟨atU,rfl⟩|⟨away,v⟩)
    · rfl
    · exact (away e).elim
    · exact (e atU).elim
    · exact one t v
  · intro e
    have l : b.offers u q := .inl ⟨rfl,rfl⟩
    rw [e] at l
    exact ne (one l o)
  · intro k d
    refine d.unvisited (p := p) m never ?_
    intro h l
    have e : h ≠ u := by rintro rfl; simp [u,Heap.cell] at l
    funext v; simp [b,e]

/-- Strictness of the information bound and the testing bound.
The two policies in the first part may disagree only on unreachable
heaps. In the second part we remove a globally fixed policy. -/
theorem finite_strict (Loc : Type) [InfiniteLoc Loc] :
    (∃ (r : Cap Loc) (X Y : Collect Loc), Sees X r ∧ Sees Y r ∧
      possibleOffers X ≠ possibleOffers Y ∧
      ∀ k, Prog k → observe (extend k X) = observe (extend k Y)) ∧
    ∃ a : Allocator Loc, a.Single ∧ ∀ k, Prog k → ∀ P Q,
      Tests (fun b => b.FiniteExtras ∧ b ≠ a) P k Q → Triple P k Q := by
  obtain ⟨a,one,rep⟩ := unvisited_single Loc
  constructor
  · let x : Row Loc := (.unit,.emp)
    obtain ⟨b,_,ne,eq⟩ := rep x
    let X := fun d => fixed d (Group.one x)
    refine ⟨_,X a,X b,fixed_sees _ _,fixed_sees _ _,?_,?_⟩
    · intro e
      have iff (c : Allocator Loc) (h : Heap Loc) (p : Loc) :
          possibleOffers (X c) x [(h,p)] ↔ c.offers h p := by
        simp [possibleOffers,X,fixed,Group.one,Allocator.supplies]
      have same (h p) : b.offers h p ↔ a.offers h p := by rw [← iff,← iff,e]
      exact ne (Allocator.eq_of_incl (fun _ _ m => (same ..).mp m) (fun _ _ m => (same ..).mpr m))
    · intro k d
      have eval (c) : observe (extend k (X c)) = k x c := by
        funext z
        simp [observe,extend_apply,Outcome.bind_mem,X,x,fixed,Group.one,and_assoc]
      rw [eval,eval,eq k d]
  · refine ⟨a,one,?_⟩
    intro k d P Q t
    refine Tests.complete ?_ d.finite_evidence (D := Allocator.FiniteExtras) (fun _ => id)
    refine Tests.substitute ?_ d t
    intro x c u
    by_cases e : c = a
    · subst c
      obtain ⟨b,m,ne,g⟩ := rep x
      exact ⟨b,⟨m.finite,ne⟩,g⟩
    · exact ⟨c,⟨u,e⟩,fun _ _ => rfl⟩

end
end CSL
