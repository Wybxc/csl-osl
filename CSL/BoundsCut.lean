import CSL.UpperCut
import CSL.BindRecovery

/-! Factor a family of whole-group upper bounds and required hits into
separate contracts for a producer and its client. The formulas use only
the existing modalities, ordinary triples and a safety bound that can
itself be expressed by one ordinary triple. -/
namespace CSL
noncomputable section
variable {Loc I J : Type} [InfiniteLoc Loc] {P M Q : Ctx Loc} {f g : Comp Loc}
  {φ W : Value Loc → HProp Loc}

/-- Safety with a result bound is observed by a single ordinary call
with a disjoint alternative, even when the real call can be silent. -/
theorem boundedBy_iff_fallback :
    BoundedBy M g φ ↔ Triple M (Bind.withFallback g)
      (Upper (Atom fun v h => v = .unit ∨ ∃ w, v = .pair .unit w ∧ φ w h)) := by
  rw [triple_upper_atom_iff]
  constructor
  · intro b
    constructor
    · intro s m x hx a z u
      rcases (Bind.fallback_eval ..).mp u with rfl|⟨rfl,e⟩|⟨y,e,rfl⟩
      · exact ⟨_,rfl,.inl rfl⟩
      · obtain ⟨_,bad,_⟩ := b m hx a _ e; cases bad
      · obtain ⟨w,k,t⟩ := b m hx a _ e
        cases Option.some.inj k
        exact ⟨_,rfl,.inr ⟨_,rfl,t⟩⟩
    · intro s _
      obtain ⟨x,m⟩ := s.live
      exact ⟨x,m,fun a => ⟨_,(Bind.fallback_eval ..).mpr (.inl rfl),.inl rfl⟩⟩
  · rintro ⟨t,_⟩ s m x p a (_|y) e
    · obtain ⟨_,bad,_⟩ := t m p a none ((Bind.fallback_eval ..).mpr (.inr (.inl ⟨rfl,e⟩)))
      cases bad
    · obtain ⟨w,k,b⟩ := t m p a _ ((Bind.fallback_eval ..).mpr (.inr (.inr ⟨y,e,rfl⟩)))
      cases Option.some.inj k
      rcases b with bad|⟨v,id,u⟩
      · cases bad
      · cases Value.pair.inj id |>.2
        exact ⟨y,rfl,u⟩

theorem boundedBy_rows :
    BoundedBy M g φ ↔ M ⊢ᶜ Upper (Atom fun v h => BoundedBy (AtRow (v,h)) g φ) := by
  constructor
  · intro b s m
    apply upper_atom.mpr
    intro x p r h y hy
    have e : y = x := (h y).mp hy
    subst y; exact b m p
  · intro h s m x p
    have b : BoundedBy (AtRow x) g φ := upper_atom.mp (h m) p
    exact b (r := Group.one x) (fun _ => Iff.rfl) rfl

/-- One shared bound can be selected on the largest actual execution
for a visible input. Each required hit has its own source row. -/
theorem wp_bounds_hits [Nonempty I] (g : Comp Loc) (B : J → Value Loc → HProp Loc)
    (W : I → Value Loc → HProp Loc) :
    wp g (Both (Alt fun j => Upper (Atom (B j))) (AllOf fun i => Lower (Upper (Atom (W i))))) =
    Both (Alt fun j => Upper (Atom fun v h => BoundedBy (AtRow (v,h)) g (B j)))
      (AllOf fun i => Lower (Upper (Atom fun v h =>
        Triple (AtRow (v,h)) g (Lower (Upper (Atom (W i))))))) := by
  funext r; apply propext
  constructor
  · intro t
    obtain ⟨s,h,⟨j,b⟩,_⟩ := wp_iff.mp t _ (spread_sees _)
    constructor
    · refine ⟨j,upper_atom.mpr ?_⟩
      intro x p m u y e a z k
      have eq : y = x := (u y).mp e
      subst y
      have o : spread r a (some x) := ⟨x,p,rfl⟩
      cases z with
      | none => exact False.elim (step_safe h o k)
      | some w => exact ⟨w,rfl,upper_atom.mp b ((exit_iff h _).mpr ⟨a,x,o,k⟩)⟩
    · intro i
      obtain ⟨φ,hit,c⟩ := (Triple.weaken t (Q' := Lower (Upper (Atom (W i))))
        (fun _ q => q.2 i)).hit_cut
      obtain ⟨x,m,n⟩ := lower_upper_atom.mp (hit (atom_has.mpr rfl))
      refine lower_upper_atom.mpr ⟨x,m,c.strengthen ?_⟩
      intro s b; rw [atRow_iff] at b; subst s
      exact upper_atom.mpr (by rintro _ rfl; exact n)
  · rintro ⟨⟨j,b⟩,hits⟩
    apply wp_iff.mpr
    intro Y h
    have out (i : I) : ∃ y, observe (extend g Y) (some y) ∧ row (W i) y := by
      obtain ⟨x,m,u⟩ := lower_upper_atom.mp (hits i)
      have t : Triple (AtRow x) g (Lower (Upper (Atom (W i)))) := u
      obtain ⟨a,o⟩ := origin h m
      obtain ⟨s,e,k⟩ := t.test a x (fun _ => Iff.rfl)
      obtain ⟨y,v,q⟩ := lower_upper_atom.mp k
      exact ⟨y,⟨a,step.mpr ⟨x,o,(e.mem _).mpr v⟩⟩,q⟩
    have guard : BoundedBy (Atom (Function.curry r.has)) g (B j) :=
      boundedBy_rows.mpr (by intro s h; rw [atom_has] at h; subst s; exact b)
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨y,e,_⟩ := out i
    have live : ∃ y, observe (extend g Y) (some y) := ⟨y,e⟩
    refine ⟨⟨_,live⟩,⟨safe_extend h ?_,fun _ => Iff.rfl⟩,⟨j,upper_atom.mpr ?_⟩,?_⟩
    · intro a x p bad
      obtain ⟨_,eq,_⟩ := guard (atom_has.mpr rfl) (seen h p) a none bad
      cases eq
    · rintro w ⟨a,l⟩
      obtain ⟨x,hx,m⟩ := step.mp l
      obtain ⟨z,e,u⟩ := guard (atom_has.mpr rfl) (seen h hx) a _ m
      cases Option.some.inj e; exact u
    · exact fun i => lower_upper_atom.mpr (out i)

/-- Separate producer and client contracts, with no premise on the
composite. The first component chooses a common bound for all its
rows. Separate lower tests may use separate contributors. -/
theorem cut_by_parts_iff [Nonempty I] (B : J → Value Loc → HProp Loc)
    (W : I → Value Loc → HProp Loc) :
    HasCut P f g (Both (Alt fun j => Upper (Atom (B j)))
      (AllOf fun i => Lower (Upper (Atom (W i))))) ↔
    (∃ A : J → Value Loc → HProp Loc, Triple P f (Alt fun j => Upper (Atom (A j))) ∧
      ∀ j, BoundedBy (Upper (Atom (A j))) g (B j)) ∧
    ∀ i, ∃ φ : Value Loc → HProp Loc, Triple P f (Lower (Upper (Atom φ))) ∧
      Triple (Upper (Atom φ)) g (Lower (Upper (Atom (W i)))) := by
  constructor
  · intro t
    have first := cut_iff_wp.mp t
    rw [wp_bounds_hits] at first
    refine ⟨⟨_,first.weaken (fun _ h => h.1),fun _ => boundedBy_rows.mpr (fun _ u => u)⟩,?_⟩
    obtain ⟨M,a,b⟩ := t
    intro i
    obtain ⟨φ,u,v⟩ := (b.weaken (Q' := Lower (Upper (Atom (W i))))
      (fun _ h => h.2 i)).hit_cut
    exact ⟨φ,a.weaken u,v⟩
  · rintro ⟨⟨A,h,bs⟩,targets⟩
    rw [cut_iff_wp,wp_bounds_hits]
    apply Triple.both
    · exact h.weaken (by rintro r ⟨j,u⟩; exact ⟨j,boundedBy_rows.mp (bs j) u⟩)
    · apply Triple.allOf
      intro i
      obtain ⟨φ,u,v⟩ := targets i
      apply u.weaken
      intro r hit
      obtain ⟨x,m,n⟩ := lower_upper_atom.mp hit
      refine lower_upper_atom.mpr ⟨x,m,v.strengthen ?_⟩
      intro s p; rw [atRow_iff] at p; subst s
      exact upper_atom.mpr (by rintro _ rfl; exact n)

/-- The shape includes every downward closed constraint. In this
general representation the index itself can be a whole group. -/
theorem upper_by_models (Q : Ctx Loc) :
    Upper Q = Alt fun j : {s // Q s} => Upper (Atom (Function.curry j.val.has)) := by
  funext r; apply propext
  constructor
  · rintro ⟨s,d,p⟩; exact ⟨⟨s,p⟩,upper_atom.mpr d⟩
  · rintro ⟨s,p⟩; exact ⟨s.val,upper_atom.mp p,s.property⟩

end
end CSL
