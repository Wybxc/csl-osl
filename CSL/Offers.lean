import CSL.Simulation

/-! Finite positive evidence for individual outcomes. A policy is
single-valued if it offers exactly one location at each heap. A finite
list of additional offers still permits repeated visits to a heap to
choose different locations. There is no finiteness assumption on the
heap space or on the set of policies. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {a b : Allocator Loc}
  {t : List (Heap Loc × Loc)} {c : Comp Loc} {x : Row Loc} {z : Option (Row Loc)}

/-- Infinitely many distinct identities away from any finite list.
Only a sequence is needed. It need not enumerate the address space. -/
theorem InfiniteLoc.distinct (xs : List Loc) :
    ∃ r : Nat → Loc, (∀ i, r i ∉ xs) ∧ ∀ i j, i < j → r i ≠ r j := by
  let pick (l : List Loc) := Classical.choose (InfiniteLoc.fresh l)
  let used : Nat → List Loc := Nat.rec xs (fun _ l => pick l :: l)
  have inc {i j} (h : i ≤ j) : used i ⊆ used j := by
    induction h with
    | refl => exact fun _ m => m
    | step _ ih => exact fun _ m => List.mem_cons_of_mem _ (ih m)
  refine ⟨fun i => pick (used i),fun i m =>
    Classical.choose_spec (InfiniteLoc.fresh (used i)) (inc (Nat.zero_le i) m),?_⟩
  intro i j h e
  have k : pick (used i) ∈ used (i+1) := List.mem_cons_self
  change pick (used i) = pick (used j) at e
  have m := inc h k
  rw [e] at m
  exact Classical.choose_spec (InfiniteLoc.fresh (used j)) m

namespace Allocator
instance : LE (Allocator Loc) := ⟨fun a b => ∀ ⦃h p⦄, a.offers h p → b.offers h p⟩

theorem eq_of_incl (l : a ≤ b) (r : b ≤ a) : a = b := by
  have e : a.offers = b.offers := funext fun _ => funext fun _ => propext ⟨fun e => l e,fun e => r e⟩
  cases a; cases b; congr

def supplies (a : Allocator Loc) (t : List (Heap Loc × Loc)) : Prop :=
  ∀ hp ∈ t, a.offers hp.1 hp.2

def Single (a : Allocator Loc) : Prop :=
  ∀ ⦃h p q⦄, a.offers h p → a.offers h q → p = q

def FiniteExtras (a : Allocator Loc) : Prop :=
  ∃ (pick : Heap Loc → Loc) (t : List (Heap Loc × Loc)),
    ∀ h p, a.offers h p ↔ p = pick h ∨ (h,p) ∈ t

theorem Single.eq (u : a.Single) (d : b ≤ a) : b = a := by
  apply eq_of_incl d
  intro h p m
  obtain ⟨q,n⟩ := b.ready h
  rw [u m (d n)]
  exact n

theorem Single.finite (u : a.Single) : a.FiniteExtras := by
  obtain ⟨pick,k⟩ := Classical.axiomOfChoice a.ready
  refine ⟨pick,[],fun h p => ⟨fun m => .inl (u m (k h)),?_⟩⟩
  rintro (rfl|e)
  · exact k h
  · cases e

/-- Retain one offered address at each heap. -/
theorem select (a : Allocator Loc) : ∃ b, Single b ∧ b ≤ a := by
  obtain ⟨pick,k⟩ := Classical.axiomOfChoice a.ready
  let b : Allocator Loc := ⟨fun h p => p = pick h,fun _ => ⟨_,rfl⟩,
    by rintro h p rfl; exact a.clear (k h)⟩
  exact ⟨b,fun _ _ _ e g => Eq.trans e (Eq.symm g),by rintro h p rfl; exact k h⟩

/-- Every requested finite table can be retained together with the
chosen default, without adding any offer outside the given policy. -/
theorem retain (ok : a.supplies t) : ∃ b, FiniteExtras b ∧ b ≤ a ∧ b.supplies t := by
  obtain ⟨pick,k⟩ := Classical.axiomOfChoice a.ready
  let offers := fun h p => p = pick h ∨ (h,p) ∈ t
  have sub {h p} (m : offers h p) : a.offers h p := by
    rcases m with rfl|e
    · exact k h
    · exact ok _ e
  let b : Allocator Loc := ⟨offers,fun _ => ⟨_,.inl rfl⟩,fun _ _ m => a.clear (sub m)⟩
  exact ⟨b,⟨pick,t,fun _ _ => Iff.rfl⟩,fun _ _ m => sub m,fun _ m => .inr m⟩

/-- Among subpolicies, a finite table determines the whole policy
exactly in the finite-extras case. Include the default at every heap
that appears in the extra list. -/
theorem finite_iff :
    a.FiniteExtras ↔ ∃ t, a.supplies t ∧ ∀ b, b ≤ a → b.supplies t → b = a := by
  constructor
  · rintro ⟨pick,t,e⟩
    refine ⟨t ++ t.map (fun k => (k.1,pick k.1)),?_,?_⟩
    · intro u m
      apply (e _ _).mpr
      rcases List.mem_append.mp m with l|r
      · exact .inr l
      · obtain ⟨w,_,rfl⟩ := List.mem_map.mp r; exact .inl rfl
    · intro b d m
      apply eq_of_incl d
      intro h p u
      rcases (e _ _).mp u with rfl|k
      · obtain ⟨q,w⟩ := b.ready h
        rcases (e _ _).mp (d w) with rfl|l
        · exact w
        · exact m (h,pick h) (List.mem_append_right _
            (List.mem_map.mpr ⟨(h,q),l,rfl⟩))
      · exact m (h,p) (List.mem_append_left _ k)
  · rintro ⟨t,m,only⟩
    obtain ⟨b,p,k,h⟩ := retain m
    exact only b k h ▸ p

end Allocator

/-- A sufficient finite table may depend on the input, policy and
individual exit or fault. This is a property of computations, never
a condition for forming a program. -/
def FiniteEvidence (c : Comp Loc) : Prop :=
  ∀ ⦃x a z⦄, c x a z → ∃ t, a.supplies t ∧ ∀ b, b.supplies t → c x b z

theorem FiniteEvidence.mono (u : FiniteEvidence c) (d : a ≤ b) (m : c x a z) : c x b z := by
  obtain ⟨_,s,k⟩ := u m
  exact k b (fun p e => d (s p e))

theorem FiniteEvidence.seq {k : Comp Loc} (u : FiniteEvidence c) (v : FiniteEvidence k) :
    FiniteEvidence (c ;; k) := by
  intro x a z m
  rcases (Outcome.bind_mem ..).mp m with ⟨rfl,bad⟩|⟨y,h,e⟩
  · obtain ⟨t,g,r⟩ := u bad
    exact ⟨t,g,fun b w => seq_fault.mpr (.inl (r b w))⟩
  · obtain ⟨s,l,p⟩ := u h
    obtain ⟨t,r,q⟩ := v e
    refine ⟨s ++ t,?_,?_⟩
    · intro w j
      exact (List.mem_append.mp j).elim (l w) (r w)
    · intro b j
      exact (Outcome.bind_mem ..).mpr (.inr
        ⟨y,p b (fun w i => j w (List.mem_append_left _ i)),
          q b (fun w i => j w (List.mem_append_right _ i))⟩)

theorem Prog.finite_evidence (p : Prog c) : FiniteEvidence c := by
  induction p with
  | bottom => exact fun _ _ _ m => m.elim
  | ret | read | write | free => exact fun _ _ _ m => ⟨[],by simp [Allocator.supplies],fun _ _ => m⟩
  | alloc w =>
    rintro x a z ⟨p,e,rfl⟩
    refine ⟨[(x.2,p)],?_,fun b h => ⟨p,h (x.2,p) (by simp),rfl⟩⟩
    intro u m; cases List.mem_singleton.mp m; exact e
  | seq _ _ l r => exact l.seq r
  | input _ ih => exact fun x _ _ m => ih x.1 m
  | choice _ ih =>
    rintro x a z ⟨i,m⟩
    obtain ⟨t,k,r⟩ := ih i m
    exact ⟨t,k,fun b p => ⟨i,r b p⟩⟩

end
end CSL
