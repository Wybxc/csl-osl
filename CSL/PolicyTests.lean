import CSL.OfferView

/-! Which families of allocation policies suffice to check ordinary
contracts? A test restricts the supporting policies of the input. It
still allows arbitrary correlations and multiple policies per row. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {a : Allocator Loc} {c : Comp Loc}
  {D : Allocator Loc → Prop} {P Q : Ctx Loc} {x y : Row Loc}

def Tests (D : Allocator Loc → Prop) (P : Ctx Loc) (c : Comp Loc) (Q : Ctx Loc) : Prop :=
  ∀ X : Collect Loc, (∀ ⦃a z⦄, X a z → D a) →
    Sat (observe X) P → Sat (observe (extend c X)) Q

/-- An observation at one tested input can only contribute some of
the desired results if *all* its replies fit. -/
theorem Tests.cover (all : ∀ P Q, Tests D P c Q → Triple P c Q)
    (ok : ∀ b, D b → ¬ c x b none ∧ ∃ u, c x b (some u))
    (hit : c x a (some y)) :
    ∃ b, D b ∧ c x b (some y) ∧ ∀ u, c x b (some u) → c x a (some u) := by
  let R : Ctx Loc := fun s => ∀ w, s.has w →
    ∃ b, D b ∧ c x b (some w) ∧ ∀ u, c x b (some u) → s.has u
  have t : Tests D (AtRow x) c R := by
    rintro X m ⟨r,h,p⟩
    rw [(atRow_iff ..).mp p] at h
    obtain ⟨b,n⟩ := origin h (x := x) rfl
    obtain ⟨u,g⟩ := (ok b (m n)).2
    let s : Cap Loc := ⟨fun w => observe (extend c X) (some w),u,b,step.mpr ⟨_,n,g⟩⟩
    have e : Sees (extend c X) s := by
      refine ⟨safe_extend h ?_,fun _ => Iff.rfl⟩
      intro d w o
      have q : w = x := seen h o
      subst w
      exact (ok d (m o)).1
    refine ⟨s,e,?_⟩
    intro w l
    obtain ⟨d,v,o,z⟩ := (exit_iff e w).mp l
    have q : v = x := seen h o
    subst v
    exact ⟨d,m o,z,fun k j => (exit_iff e k).mpr ⟨_,_,o,j⟩⟩
  obtain ⟨s,h,j⟩ := (all _ _ t).test a x (fun _ => Iff.rfl)
  obtain ⟨b,m,n,d⟩ := j _ ((h.mem y).mp hit)
  exact ⟨b,m,n,fun u e => (h.mem u).mpr (d u e)⟩

/-- Every indexed input, including an empty or faulty one, can be
represented by one restricted input uniformly for all future calls. -/
theorem finite_representatives (full : ∀ a, Allocator.FiniteExtras a → D a) (X : Collect Loc) :
    ∃ Y : Collect Loc, (∀ ⦃b z⦄, Y b z → D b) ∧ observe X = observe Y ∧
      ∀ k, FiniteEvidence k → observe (extend k X) = observe (extend k Y) := by
  let Y : Collect Loc := fun b z => D b ∧ ∃ a, b ≤ a ∧ X a z
  have same : observe X = observe Y := by
    funext z; apply propext
    constructor
    · rintro ⟨a,m⟩
      obtain ⟨b,p,d⟩ := a.select
      exact ⟨b,full _ p.finite,a,d,m⟩
    · rintro ⟨_,_,a,_,m⟩; exact ⟨a,m⟩
  refine ⟨Y,fun _ _ e => e.1,same,offer_observations_iff.mpr ⟨by rw [same],?_⟩⟩
  funext w t; apply propext
  constructor
  · rintro ⟨a,h,m⟩
    obtain ⟨b,p,d,q⟩ := Allocator.retain m
    exact ⟨b,⟨full _ p,a,d,h⟩,q⟩
  · rintro ⟨_,⟨_,a,d,h⟩,q⟩
    exact ⟨a,h,fun u m => d (q u m)⟩

theorem Tests.complete (t : Tests D P c Q) (h : FiniteEvidence c)
    (full : ∀ a, Allocator.FiniteExtras a → D a) : Triple P c Q := by
  intro X p
  obtain ⟨Y,m,e,r⟩ := finite_representatives full X
  rw [e] at p
  rw [r c h]
  exact t Y m p

/-- A semantic experiment issues a special reply for a simultaneous
finite table and reports every individual offer. It makes no queries
about the absence of an offer. It is not an object program. -/
theorem finite_tests_iff :
    (∀ k, FiniteEvidence k → ∀ P Q, Tests D P k Q → Triple P k Q) ↔
      ∀ a, Allocator.FiniteExtras a → D a := by
  refine ⟨?_,fun full _ h _ _ t => t.complete h full⟩
  intro test a small
  obtain ⟨t,m,only⟩ := Allocator.finite_iff.mp small
  let x : Row Loc := (.unit,.emp)
  let c : Comp Loc := fun _ b z =>
    (b.supplies t ∧ z = some x) ∨ ∃ h p, b.offers h p ∧ z = some (.loc p,h)
  have d : FiniteEvidence c := by
    rintro _ b z (⟨s,e⟩|⟨h,p,o,e⟩)
    · exact ⟨t,s,fun _ r => .inl ⟨r,e⟩⟩
    · refine ⟨[(h,p)],?_,fun _ r => .inr ⟨h,p,r (h,p) (by simp),e⟩⟩
      intro u i; cases List.mem_singleton.mp i; exact o
  have ok (b : Allocator Loc) (_ : D b) : ¬ c x b none ∧ ∃ y, c x b (some y) := by
    obtain ⟨p,o⟩ := b.ready .emp
    refine ⟨?_,_,.inr ⟨_,_,o,rfl⟩⟩
    rintro (⟨_,e⟩|⟨_,_,_,e⟩) <;> cases e
  obtain ⟨b,i,w,s⟩ := Tests.cover (test _ d) (a := a) (x := x) ok (y := x) (.inl ⟨m,rfl⟩)
  have sub : b ≤ a := by
    intro h p q
    rcases s _ (.inr ⟨h,p,q,rfl⟩) with ⟨_,e⟩|⟨_,_,o,e⟩
    · simp [x] at e
    · cases e; exact o
  rcases w with ⟨l,_⟩|⟨_,_,_,e⟩
  · exact only b sub l ▸ i
  · simp [x] at e

/-- In this class, the apparently weaker requirement of preserving
contract validity already gives a common representative for every
continuation and every input. -/
theorem offer_representatives_iff :
    (∀ X : Collect Loc, ∃ Y : Collect Loc, (∀ ⦃b z⦄, Y b z → D b) ∧ observe X = observe Y ∧
      ∀ k, FiniteEvidence k → observe (extend k X) = observe (extend k Y)) ↔
      ∀ a, Allocator.FiniteExtras a → D a := by
  refine ⟨?_,finite_representatives⟩
  intro h
  refine (finite_tests_iff (D := D)).mp ?_
  intro k d P Q test X p
  obtain ⟨Y,m,e,s⟩ := h X
  rw [e] at p
  rw [s k d]
  exact test Y m p

end
end CSL
