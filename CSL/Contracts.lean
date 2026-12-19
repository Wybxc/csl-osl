import CSL.Cut
import CSL.Fiber
import CSL.Primitives

/-! Ordinary contracts as evidence for full product framing.
No new assertion or program predicate is needed. The explicit currying of
membership appears only in the semantic characterizations below. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {c f g : Comp Loc} {P Q W D M : Ctx Loc}
  {s : Cap Loc}

/-- Neither postcondition needs to be tight on its own. -/
theorem Triple.independent_with (t : Triple P c Q) (hc : Prog c)
    (aux : Triple P c D) (joint : Tight (Both Q D)) (R : HCtx Loc) :
    Triple (Sep P R) c (Sep Q R) := by
  apply ((t.both aux).independent hc joint R).weaken
  rintro _ ⟨u,T,d,e,q,h⟩
  exact ⟨u,T,d,e,q.1,h⟩

/-- This equivalence tests the strength of *one fixed auxiliary post*.
The proof uses Reach only to characterize existence, never in the
contract handed to a client. It does not characterize full framing. -/
theorem Triple.joint_iff_reach (t : Triple P c Q) :
    (∃ D, Triple P c D ∧ Tight (Both Q D)) ↔ Tight (Reach P c) := by
  constructor
  · rintro ⟨D,u,j⟩ r s a b l
    exact j (reach_le (t.both u) a) (reach_le (t.both u) b) l
  · intro h
    refine ⟨Reach P c,?_,fun _ _ a b => h a.2 b.2⟩
    intro X p
    obtain ⟨r,k,_⟩ := t X p
    exact ⟨r,k,X,p,k⟩

/-- A local certificate may be shared by many inputs. Its precondition
only needs to cover the current visible group. Overlaps are harmless. -/
theorem Triple.independent_of_cover (t : Triple P c Q) (hc : Prog c)
    (cert : ∀ s, P s → ∃ W D, W s ∧ Triple W c D ∧ Tight (Both Q D)) (R : HCtx Loc) :
    Triple (Sep P R) c (Sep Q R) := by
  rintro X ⟨r,h,s,T,d,e,p,l⟩
  obtain ⟨W,D,w,a,j⟩ := cert s p
  have base := t.strengthen (P' := Both P W) (fun _ b => b.1)
  have aux := a.strengthen (P' := Both P W) (fun _ b => b.2)
  exact (base.independent_with hc aux j R).run h ⟨s,T,d,e,⟨p,w⟩,l⟩

/-- At a fixed input, admitting a joint certificate is equivalent to a
single complete visible output over *all* indexings of the input.
One direction uses the maximal indexing of s and monotonicity of exits. -/
theorem Triple.atom_post_iff (t : Triple P c Q) (p : P s) :
    (∃ u : Cap Loc, Triple (Atom (Function.curry s.has)) c (Atom (Function.curry u.has))) ↔
      ∃ W D, W s ∧ Triple W c D ∧ Tight (Both Q D) := by
  constructor
  · rintro ⟨u,a⟩
    refine ⟨_,_,atom_has.mpr rfl,a,?_⟩
    intro r t hr ht _
    exact (atom_has.mp hr.2).trans (atom_has.mp ht.2).symm
  · rintro ⟨W,D,w,a,j⟩
    have b := (t.strengthen (P' := Both P W) (fun _ h => h.1)).both
      (a.strengthen (fun _ h => h.2))
    obtain ⟨u,hu,q⟩ := b.run (spread_sees s) ⟨p,w⟩
    refine ⟨u,?_⟩
    rintro X ⟨r,h,e⟩
    have eq := atom_has.mp e; subst r
    obtain ⟨v,hv,m⟩ := b.run h ⟨p,w⟩
    exact ⟨v,hv,atom_has.mpr (j m q (exits_mono (sub_spread h (Group.incl_refl s)) hv hu))⟩

/-- The disjunction is *between* ordinary triples. A disjunction inside
a single postcondition would make the decision vary with the indexing. -/
theorem atom_post_iff_tests (s : Cap Loc) (c : Comp Loc) :
    (∃ u : Cap Loc, Triple (Atom (Function.curry s.has)) c (Atom (Function.curry u.has))) ↔
    ∀ φ : Value Loc → HProp Loc,
      Triple (Atom (Function.curry s.has)) c (Lower (Upper (Atom φ))) ∨
      Triple (Atom (Function.curry s.has)) c (Upper (Atom (fun v h => ¬ φ v h))) := by
  constructor
  · rintro ⟨u,t⟩ φ
    by_cases h : ∃ y, u.has y ∧ row φ y
    · left; apply t.weaken
      intro _ e; rw [atom_has.mp e]; exact lower_upper_atom.mpr h
    · right; apply t.weaken
      intro _ e; rw [atom_has.mp e]
      exact upper_atom.mpr (fun y hy m => h ⟨y,hy,m⟩)
  · intro h
    have live : Triple (Atom (Function.curry s.has)) c (fun _ => True) := by
      rcases h (fun _ => emp) with a|a <;> exact a.weaken (fun _ _ => trivial)
    obtain ⟨u,hu,_⟩ := live.run (spread_sees s) (atom_has.mpr rfl)
    refine ⟨u,?_⟩
    rintro X ⟨r,k,b⟩
    have eq := atom_has.mp b; subst r
    obtain ⟨v,hv,_⟩ := live.run k (atom_has.mpr rfl)
    refine ⟨v,hv,atom_has.mpr (Group.eq_of_incl
      (exits_mono (sub_spread k (Group.incl_refl s)) hv hu) ?_)⟩
    intro y hy
    rcases h (fun v f => (v,f) = y) with pos|neg
    · have m := (sat_iff hv _).mp (pos.run k (atom_has.mpr rfl))
      obtain ⟨z,hz,e⟩ := lower_upper_atom.mp m
      change z = y at e; exact e ▸ hz
    · have m := (sat_iff hu _).mp (neg.run (spread_sees s) (atom_has.mpr rfl))
      exact False.elim (upper_atom.mp m hy rfl)

/-- Bind with a functional intermediate contract. Different input groups
may have different complete intermediate and final results. -/
theorem atom_post_bind
    (t : Triple (Atom (Function.curry s.has)) f M)
    (a : ∃ u : Cap Loc, Triple (Atom (Function.curry s.has)) f (Atom (Function.curry u.has)))
    (b : ∀ u, M u → ∃ v : Cap Loc, Triple (Atom (Function.curry u.has)) g
      (Atom (Function.curry v.has))) :
    ∃ v : Cap Loc, Triple (Atom (Function.curry s.has)) (f ;; g) (Atom (Function.curry v.has)) := by
  obtain ⟨u,h⟩ := a
  obtain ⟨r,_,q,e⟩ := (t.both h).run (spread_sees s) (atom_has.mpr rfl)
  have eq := atom_has.mp e; subst r
  obtain ⟨v,k⟩ := b u q
  exact ⟨v,h.bind k⟩

theorem sum_atoms [Nonempty I] (s : I → Cap Loc) :
    SumOf (fun i => Atom (Function.curry (s i).has)) =
      Atom (Function.curry (Group.merge s).has) := by
  funext r; apply propext
  constructor
  · rintro ⟨t,rfl,p⟩
    have eq : t = s := funext fun i => atom_has.mp (p i)
    subst t; exact atom_has.mpr rfl
  · intro h
    exact ⟨s,atom_has.mp h,fun _ => atom_has.mpr rfl⟩

theorem atom_post_choice [Nonempty I] {k : I → Comp Loc}
    (a : ∀ i, ∃ u : Cap Loc, Triple P (k i) (Atom (Function.curry u.has))) :
    ∃ u : Cap Loc, Triple P (choice k) (Atom (Function.curry u.has)) := by
  obtain ⟨u,h⟩ := Classical.axiomOfChoice a
  refine ⟨Group.merge u,?_⟩
  rw [← sum_atoms]
  exact Triple.choice h

theorem atom_post_sum [Nonempty I] {s : I → Cap Loc}
    (a : ∀ i, ∃ u : Cap Loc, Triple (Atom (Function.curry (s i).has)) c
      (Atom (Function.curry u.has))) :
    ∃ u : Cap Loc, Triple (Atom (Function.curry (Group.merge s).has)) c
      (Atom (Function.curry u.has)) := by
  obtain ⟨u,h⟩ := Classical.axiomOfChoice a
  refine ⟨Group.merge u,?_⟩
  rw [← sum_atoms,← sum_atoms]
  exact Triple.sumOf h

theorem into_fusion (P : Ctx Loc) : P ⊢ᶜ Fusion P := by
  intro r h
  refine ⟨Unit,inferInstance,fun _ => r,?_,fun _ => h⟩
  exact Group.ext (fun x => ⟨fun b => ⟨(),b⟩,by rintro ⟨_,a⟩; exact a⟩)

theorem fusion_atom (φ : Value Loc → HProp Loc) : Fusion (Atom φ) = Atom φ := by
  funext r; apply propext; constructor
  · rintro ⟨J,inst,s,rfl,h⟩ x
    constructor
    · rintro ⟨i,hx⟩; exact (h i x).mp hx
    · intro hx; obtain ⟨i⟩ := inst
      exact ⟨i,(h i x).mpr hx⟩
  · exact fun h => into_fusion _ h

/-- The background is fixed in this distributivity law. Using unrelated
witnesses for its different occurrences would lose cross-pairs. -/
theorem sep_sumOf [Nonempty I] (A : I → Ctx Loc) (T : Group (Heap Loc)) :
    Sep (SumOf A) (· = T) = SumOf (fun i => Sep (A i) (· = T)) := by
  have merge (s : I → Cap Loc) :
      tensor (Group.merge s) T = Group.merge (fun i => tensor (s i) T) := by
    apply Group.ext; intro x
    constructor
    · rintro ⟨z,h,⟨i,hz⟩,a,rfl⟩; exact ⟨i,z,h,hz,a,rfl⟩
    · rintro ⟨i,z,h,hz,a,rfl⟩; exact ⟨z,h,⟨i,hz⟩,a,rfl⟩
  funext r; apply propext
  constructor
  · rintro ⟨s,t,h,rfl,⟨u,rfl,p⟩,rfl⟩
    refine ⟨_,merge u,fun i => ⟨u i,_,?_,rfl,p i,rfl⟩⟩
    exact fun _ _ a b => h ⟨i,a⟩ b
  · rintro ⟨w,rfl,h⟩
    obtain ⟨s,e⟩ := Classical.axiomOfChoice (fun i => h i)
    have each (i : I) : Cross (s i) T ∧ w i = tensor (s i) T ∧ A i (s i) := by
      obtain ⟨_,d,u,p,rfl⟩ := e i; exact ⟨d,u,p⟩
    refine ⟨Group.merge s,T,?_,?_,⟨s,rfl,fun i => (each i).2.2⟩,rfl⟩
    · rintro _ _ ⟨i,a⟩ b; exact (each i).1 a b
    · rw [merge]; exact congrArg Group.merge (funext fun i => (each i).2.1)

/-- Choose the *actual* background once, then reuse it in Input Sum.
The final background assertion R is arbitrary. -/
theorem Triple.independent_sum [Nonempty I] {A B : I → Ctx Loc}
    (t : ∀ i (T : Group (Heap Loc)), Triple (Sep (A i) (· = T)) c (Sep (B i) (· = T)))
    (R : HCtx Loc) : Triple (Sep (SumOf A) R) c (Sep (SumOf B) R) := by
  rintro X ⟨r,h,s,T,d,e,p,l⟩
  have u : Triple (Sep (SumOf A) (· = T)) c (Sep (SumOf B) (· = T)) := by
    rw [sep_sumOf,sep_sumOf]
    exact Triple.sumOf (fun i => t i T)
  obtain ⟨o,k,v,_,f,w,q,rfl⟩ := u.run h ⟨s,T,d,e,p,rfl⟩
  exact ⟨o,k,v,_,f,w,q,l⟩

theorem Triple.independent_fusion
    (t : ∀ T : Group (Heap Loc), Triple (Sep P (· = T)) c (Sep Q (· = T))) (R : HCtx Loc) :
    Triple (Sep (Fusion P) R) c (Sep (Fusion Q) R) := by
  rintro X ⟨r,h,s,T,d,e,⟨J,inst,p⟩,l⟩
  have u := Triple.independent_sum (A := fun _ : J => P) (B := fun _ => Q)
    (fun _ => t) R
  obtain ⟨o,k,v,S,f,w,q,g⟩ := u.run h ⟨s,T,d,e,p,l⟩
  exact ⟨o,k,v,S,f,w,⟨J,inst,q⟩,g⟩

/-- A partial key can classify just a subset of the values. Nonempty
slices alone impose no constraint on values outside that subset. -/
theorem fusion_by_partial_key (K : Value Loc → I → Prop)
    (unique : ∀ v i j, K v i → K v j → i = j) (Q : Ctx Loc) :
    Fusion (Both Q (Alt fun a => Upper (Atom (fun v _ => K v a)))) =
      Both (Upper (Atom (fun v _ => ∃ a, K v a)))
        (AllOf fun a => Cond (fun v _ => K v a) (Fusion Q)) := by
  funext r; apply propext; constructor
  · intro h
    constructor
    · obtain ⟨J,inst,s,rfl,g⟩ := h
      apply upper_atom.mpr
      rintro _ ⟨i,hx⟩
      obtain ⟨a,u⟩ := (g i).2
      exact ⟨a,upper_atom.mp u hx⟩
    intro a u part
    apply fusion_iff_tests.mpr
    intro φ hit
    obtain ⟨x,hx,p⟩ := lower_upper_atom.mp hit
    obtain ⟨g,e⟩ := (part x).mp hx
    have test : Lower (Upper (Atom (fun v f => φ v f ∧ K v a))) r :=
      lower_upper_atom.mpr ⟨x,g,p,e⟩
    obtain ⟨s,d,⟨q,b,t⟩,w⟩ := fusion_iff_tests.mp h _ test
    obtain ⟨y,hy,m,n⟩ := lower_upper_atom.mp w
    have eq := unique y.1 b a (upper_atom.mp t hy) n
    subst b
    exact ⟨s,fun z hz => (part z).mpr ⟨d hz,upper_atom.mp t hz⟩,q,
      lower_upper_atom.mpr ⟨y,hy,m⟩⟩
  · rintro ⟨domain,h⟩
    apply fusion_iff_tests.mpr
    intro φ hit
    obtain ⟨x,hx,p⟩ := lower_upper_atom.mp hit
    obtain ⟨a,hk⟩ := upper_atom.mp domain hx
    let u : Cap Loc := ⟨fun y => r.has y ∧ K y.1 a,x,hx,hk⟩
    have e := h a u (fun _ => Iff.rfl)
    obtain ⟨s,d,q,w⟩ := fusion_iff_tests.mp e φ (lower_upper_atom.mpr ⟨x,⟨hx,hk⟩,p⟩)
    exact ⟨s,fun _ b => (d b).1,⟨q,a,upper_atom.mpr (fun _ b => (d b).2)⟩,w⟩

/-- A total key discharges the coverage premise for free. -/
theorem fusion_by_key (k : Value Loc → I) (Q : Ctx Loc) :
    Fusion (Both Q (Alt fun a => Upper (Atom (fun v _ => k v = a)))) =
      AllOf (fun a => Cond (fun v _ => k v = a) (Fusion Q)) := by
  rw [fusion_by_partial_key (fun v a => k v = a) (fun _ _ _ e f => e.symm.trans f)]
  funext r; apply propext
  exact ⟨fun h => h.2,fun h => ⟨upper_atom.mpr (fun _ _ => ⟨_,rfl⟩),h⟩⟩

end
end CSL
