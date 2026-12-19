import CSL.FrameTests
import CSL.Coverage
import CSL.Witness

/-! A test for every visible result, using only existing triples.
A result can have different sources within a group. Only one source
needs to supply it regardless of the policy. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {c : Comp Loc}
  {φ : Value Loc → HProp Loc}

/-- For every candidate row either a group contract excludes it or
one input is a guaranteed source of it. The disjunction is at the
level of contracts. No common source for different rows is needed. -/
theorem Triple.independent_iff_sources (t : Triple P c Q) (hc : Prog c) :
    (∀ R, Triple (Sep P R) c (Sep Q R)) ↔
      ∀ s : Cap Loc, P s → (∃ p, ∀ x, s.has x → x.2.get p = none) → ∀ y : Row Loc,
        Triple (Atom (Function.curry s.has)) c (Upper (Atom fun v h => (v,h) ≠ y)) ∨
        ∃ x, s.has x ∧ Triple (AtRow x) c (Lower (AtRow y)) := by
  rw [t.independent_iff_atom_post hc]
  constructor
  · intro e s hs free y
    obtain ⟨u,a⟩ := e s hs free
    by_cases k : u.has y
    · right
      obtain ⟨bound,must⟩ := (triple_atom_iff u).mp a
      have m : Atom (Function.curry s.has) s := atom_has.mpr rfl
      obtain ⟨x,hx,all⟩ := must y k m
      refine ⟨x,hx,lower_point_iff.mpr fun b => ⟨?_,?_⟩⟩
      · intro bad; obtain ⟨_,eq,_⟩ := bound m hx b none bad; contradiction
      · obtain ⟨z,q,d⟩ := all b
        change z = y at d; exact d ▸ q
    · left
      apply a.weaken
      intro r h; rw [atom_has.mp h]
      apply upper_atom.mpr
      intro z hz eq
      change z = y at eq; exact k (eq ▸ hz)
  · intro test s hs free
    obtain ⟨u,g,_⟩ := t.run (spread_sees s) hs
    refine ⟨u,?_⟩
    rintro X ⟨r,h,b⟩
    have eq := atom_has.mp b; subst r
    obtain ⟨v,k,_⟩ := t.run h hs
    refine ⟨v,k,atom_has.mpr (Group.eq_of_incl
      (exits_mono (sub_spread h (Group.incl_refl s)) k g) ?_)⟩
    intro y m
    rcases test s hs free y with ban|⟨x,hx,source⟩
    · have no := (sat_iff g _).mp (ban.run (spread_sees s) (atom_has.mpr rfl))
      exact (upper_atom.mp no m rfl).elim
    · obtain ⟨a,q⟩ := origin h hx
      exact (exit_iff k y).mpr ⟨a,x,q,(lower_point_iff.mp source a).2⟩

/-- For an upper bound on an Atom, independence really does require
policy independence at each admissible input row. Other inputs are free. -/
theorem Triple.independent_iff_rows (t : Triple (Upper (Atom φ)) c Q) (hc : Prog c) :
    (∀ R, Triple (Sep (Upper (Atom φ)) R) c (Sep Q R)) ↔
      ∀ x, row φ x → ∀ a b, c x a = c x b := by
  rw [t.independent_iff_atom_post hc]
  constructor
  · intro e x hx a b
    have p : Upper (Atom φ) (Group.one x) := upper_atom.mpr (by rintro _ rfl; exact hx)
    obtain ⟨r,hr⟩ := x.2.fresh
    obtain ⟨u,h⟩ := e _ p ⟨r,by rintro _ rfl; exact hr⟩
    have at_policy (d) : Represents (c x d) u := by
      obtain ⟨v,g,q⟩ := h.test d x (atom_has.mpr rfl)
      exact (atom_has.mp q) ▸ g
    funext z; apply propext
    cases z with
    | none => exact iff_of_false (at_policy a).safe (at_policy b).safe
    | some y => exact ((at_policy a).mem y).trans ((at_policy b).mem y).symm
  · intro blind s hs _
    obtain ⟨u,g,_⟩ := t.run (spread_sees s) hs
    refine ⟨u,?_⟩
    rintro X ⟨r,h,b⟩
    have eq := atom_has.mp b; subst r
    obtain ⟨v,k,_⟩ := t.run h hs
    refine ⟨v,k,atom_has.mpr (Group.eq_of_incl
      (exits_mono (sub_spread h (Group.incl_refl s)) k g) ?_)⟩
    intro y m
    obtain ⟨a,x,hx,e⟩ := (exit_iff g y).mp m
    have mem := seen (spread_sees s) hx
    obtain ⟨b,q⟩ := origin h mem
    exact (exit_iff k y).mpr ⟨b,x,q,by rw [blind x (upper_atom.mp hs mem) b a]; exact e⟩

end
end CSL
