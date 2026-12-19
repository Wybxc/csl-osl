import CSL.BoundsCut

/-! Which assertions can be expressed by one downward condition and
required hits? The answer is order convexity among nonempty groups.
No new assertion constructors are needed. -/
namespace CSL
noncomputable section
variable {Loc I J : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {f g : Comp Loc}

/-- Use the complement of each forbidden row set. A set is forbidden
if it contains no model of Q. This includes the empty set, so at least
one target is present even when Q holds on every group. -/
theorem lower_by_hits (Q : Ctx Loc) :
    ∃ I : Type, Nonempty I ∧ ∃ W : I → Value Loc → HProp Loc,
      Lower Q = AllOf fun i => Lower (Upper (Atom (W i))) := by
  let I := {t : Row Loc → Prop // ∀ r, Q r → ¬ ∀ x, r.has x → t x}
  have ne : Nonempty I := by
    refine ⟨⟨fun _ => False,?_⟩⟩
    intro r _ h
    obtain ⟨x,m⟩ := r.live
    exact h x m
  refine ⟨I,ne,fun t v h => ¬ t.val (v,h),?_⟩
  funext r; apply propext
  constructor
  · rintro ⟨s,d,u⟩ t
    apply Classical.byContradiction
    intro no
    apply t.property s u
    intro x m
    exact Classical.byContradiction fun k => no (lower_upper_atom.mpr ⟨x,d m,k⟩)
  · intro all
    apply Classical.byContradiction
    intro bad
    let t : I := ⟨r.has,fun s u d => bad ⟨s,fun x => d x,u⟩⟩
    obtain ⟨_,m,n⟩ := lower_upper_atom.mp (all t)
    exact n m

theorem bounds_iff_convex :
    Both (Upper Q) (Lower Q) = Q ↔
      ∀ r s t, Q r → Q t → r ≤ s → s ≤ t → Q s := by
  constructor
  · intro e r s t l u a b
    exact (congrFun e s) ▸ (show Both (Upper Q) (Lower Q) s from ⟨⟨t,b,u⟩,r,a,l⟩)
  · intro convex
    funext s; apply propext
    refine ⟨?_,fun m => ⟨⟨s,Group.incl_refl _,m⟩,s,Group.incl_refl _,m⟩⟩
    rintro ⟨⟨t,b,u⟩,r,a,l⟩
    exact convex _ _ _ l u a b

/-- No uniform bound on the number of indices is assumed. -/
theorem convex_iff_bounds_hits :
    (∀ r s t, Q r → Q t → r ≤ s → s ≤ t → Q s) ↔
    ∃ (J I : Type), Nonempty I ∧ ∃ (B : J → Value Loc → HProp Loc) (W : I → Value Loc → HProp Loc),
      Q = Both (Alt fun j => Upper (Atom (B j))) (AllOf fun i => Lower (Upper (Atom (W i)))) := by
  constructor
  · intro h
    obtain ⟨I,ne,W,e⟩ := lower_by_hits Q
    have k := (bounds_iff_convex.mpr h).symm
    rw [upper_by_models,e] at k
    exact ⟨_,I,ne,_,W,k⟩
  · rintro ⟨J,I,_,B,W,rfl⟩ r s t ⟨_,lo⟩ ⟨⟨j,u⟩,_⟩ a b
    refine ⟨⟨j,upper_atom.mpr (fun _ m => upper_atom.mp u (b m))⟩,?_⟩
    intro i
    obtain ⟨x,m,w⟩ := lower_upper_atom.mp (lo i)
    exact lower_upper_atom.mpr ⟨x,a m,w⟩

/-- The same two index types suffice before the call. -/
theorem wp_convex (g : Comp Loc)
    (convex : ∀ r s t, Q r → Q t → r ≤ s → s ≤ t → Q s) :
    ∀ r s t, wp g Q r → wp g Q t → r ≤ s → s ≤ t → wp g Q s := by
  obtain ⟨J,I,ne,B,W,rfl⟩ := convex_iff_bounds_hits.mp convex
  letI := ne
  rw [convex_iff_bounds_hits,wp_bounds_hits]
  exact ⟨J,I,ne,_,_,rfl⟩

/-- Thus every existing cut with this kind of conclusion admits
a convex intermediate contract, regardless of the entrance. -/
theorem convex_middle (cut : HasCut P f g Q)
    (convex : ∀ r s t, Q r → Q t → r ≤ s → s ≤ t → Q s) :
    ∃ M, (∀ r s t, M r → M t → r ≤ s → s ≤ t → M s) ∧ Triple P f M ∧ Triple M g Q :=
  ⟨wp g Q,wp_convex g convex,cut_iff_wp.mp cut,triple_iff_wp.mpr (fun _ h => h)⟩

theorem wp_identity (Q : Ctx Loc) : wp (CSL.ret id) Q = Q := by
  funext s; apply propext
  constructor
  · intro m
    have id : extend (CSL.ret id) (spread s) = spread s := by
      change (spread s >>= pure) = spread s; rw [bind_pure]
    have t := wp_iff.mp m _ (spread_sees s)
    rw [id] at t; exact (sat_iff (spread_sees _) _).mp t
  · exact fun m => triple_iff_wp.mp (Triple.identity Q) m

/-- Relative minimality of an assertion language for a given suffix
and postcondition. Entrances are unrestricted and identity is available.
A restricted form of cut works uniformly iff it expresses this one wp. -/
theorem middle_forms_iff (A : Ctx Loc → Prop) (g : Comp Loc) (Q : Ctx Loc) :
    (∀ P f, HasCut P f g Q → ∃ M, A M ∧ Triple P f M ∧ Triple M g Q) ↔ A (wp g Q) := by
  constructor
  · intro all
    have t : Triple (wp g Q) g Q := triple_iff_wp.mpr (fun _ h => h)
    obtain ⟨M,u,i,k⟩ := all (wp g Q) (CSL.ret id) (cut_id_iff.mpr t)
    have l := triple_iff_wp.mp i
    rw [wp_identity] at l
    have e : M = wp g Q := funext fun _ =>
      propext ⟨fun m => triple_iff_wp.mp k m,fun m => l m⟩
    exact e ▸ u
  · exact fun a _ _ t => ⟨_,a,cut_iff_wp.mp t,triple_iff_wp.mpr (fun _ h => h)⟩

/-- A postcondition permits convex public intermediates for every
suffix and every existing public cut exactly when it is convex. -/
theorem convex_middle_iff :
    (∀ P f g, HasCut P f g Q →
      ∃ M, (∀ r s t, M r → M t → r ≤ s → s ≤ t → M s) ∧ Triple P f M ∧ Triple M g Q) ↔
    ∀ r s t, Q r → Q t → r ≤ s → s ≤ t → Q s := by
  refine ⟨?_,fun convex _ _ _ t => convex_middle t convex⟩
  intro all
  let A := fun M : Ctx Loc => ∀ r s t, M r → M t → r ≤ s → s ≤ t → M s
  have h := (middle_forms_iff A (CSL.ret id) Q).mp (fun P f => all P f _)
  rw [wp_identity] at h
  exact h

/-- At a particular entrance the weakest precondition need not itself
be convex. The least convex assertion containing the reachable groups
is the exact test for the existence of such an intermediate. -/
theorem convex_cut_iff :
    (∃ M, (∀ r s t, M r → M t → r ≤ s → s ≤ t → M s) ∧ Triple P f M ∧ Triple M g Q) ↔
      Triple P f (fun _ => True) ∧
      Triple (Both (Upper (Reach P f)) (Lower (Reach P f))) g Q := by
  constructor
  · rintro ⟨M,h,u,v⟩
    refine ⟨u.weaken (fun _ _ => trivial),v.strengthen ?_⟩
    rintro s ⟨⟨t,b,hi⟩,r,a,lo⟩
    exact h _ _ _ (reach_le u lo) (reach_le u hi) a b
  · rintro ⟨p,u⟩
    refine ⟨_,?_,triple_iff_reach.mpr
      ⟨p,fun r m => ⟨⟨r,Group.incl_refl _,m⟩,r,Group.incl_refl _,m⟩⟩,u⟩
    rintro r s t ⟨_,x,e,d⟩ ⟨⟨y,b,m⟩,_⟩ rs st
    exact ⟨⟨y,Group.incl_trans st b,m⟩,x,Group.incl_trans e rs,d⟩

end
end CSL
