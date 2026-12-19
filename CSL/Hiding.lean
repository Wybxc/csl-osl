import CSL.Bind

/-! Hiding the argument of a call at the level of assertions.
The result carries no extra coordinate. The order of an outer shared
witness and the row-wise existential is significant. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {f g : Comp Loc}
attribute [local instance] Cap.nonempty_values

/-- Traditional dependent return for an exact intermediate atom.
An empty input slice imposes no obligations and cannot contribute a
witness to the hidden output. -/
theorem Triple.bind_atom {F : Value Loc → HProp Loc}
    {R : Value Loc → Value Loc → HProp Loc}
    (first : Triple P f (Atom F))
    (body : ∀ x, (∃ h, F x h) → Triple (UnitAtom (F x)) (constVal x ;; g) (Atom (R x))) :
    Triple P (f ;; g) (Atom fun y h => ∃ x, (∃ u, F x u) ∧ R x y h) := by
  apply first.bind
  apply Triple.on_groups.mpr
  intro r m
  rw [atom_fibers]
  let J := {x : Value Loc // ∃ h, r.has (x,h)}
  have live (j : J) : ∃ h, F j.val h := by
    obtain ⟨h,u⟩ := j.property
    exact ⟨h,(m _).mp u⟩
  have part (j : J) :
      Triple (Atom fun v h => v = j.val ∧ r.has (j.val,h)) g (Atom (R j.val)) := by
    have eq : (fun h => r.has (j.val,h)) = F j.val :=
      funext fun h => propext (m (j.val,h))
    apply (Triple.fixed_arg _ _).mp
    rw [eq]; exact body j.val (live j)
  apply (Triple.sumOf part).weaken
  rintro _ ⟨s,rfl,e⟩ y
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val,live j,(e j y).mp h⟩
  · rintro ⟨x,⟨h,u⟩,t⟩
    let j : J := ⟨x,h,(m _).mpr u⟩
    exact ⟨j,(e j y).mpr t⟩

/-- Recombine possible heap fibers without changing the set of
arguments. A semantic analysis of the information retained by fixed
arguments, with no new assertion syntax. -/
def recombine (M : Ctx Loc) : Ctx Loc := fun r =>
  ∀ x, (∃ h, r.has (x,h)) → ∃ t, M t ∧
    (∀ v, (∃ h, r.has (v,h)) ↔ ∃ h, t.has (v,h)) ∧
    ∀ h, r.has (x,h) ↔ t.has (x,h)

theorem to_recombine (M : Ctx Loc) : M ⊢ᶜ recombine M :=
  fun r h _ _ => ⟨r,h,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem recombine_mono {M N : Ctx Loc} (h : M ⊢ᶜ N) : recombine M ⊢ᶜ recombine N := by
  intro r m x u
  obtain ⟨s,k,e,d⟩ := m x u
  exact ⟨s,h k,e,d⟩

theorem recombine_twice (M : Ctx Loc) : recombine (recombine M) ⊢ᶜ recombine M := by
  intro r m x u
  obtain ⟨s,k,e,d⟩ := m x u
  obtain ⟨t,n,f,c⟩ := k x ((e x).mp u)
  exact ⟨t,n,fun v => (e v).trans (f v),fun h => (d h).trans (c h)⟩

/-- Even if the entire support is supplied to each heap-group predicate,
independent arguments preserve exactly the assertions closed under
recombining whole fibers at a fixed support. Neither implication assumes
that groups or supports are finite. -/
theorem factor_by_value_iff (M : Ctx Loc) :
    (∃ H : (Value Loc → Prop) → Value Loc → HCtx Loc,
      ∀ r : Cap Loc, M r ↔
        ∀ x (s : Group (Heap Loc)), (∀ h, s.has h ↔ r.has (x,h)) →
          H (fun v => ∃ h, r.has (v,h)) x s) ↔
    recombine M ⊢ᶜ M := by
  constructor
  · rintro ⟨H,m⟩ r pieces
    apply (m r).mpr
    intro x s col
    obtain ⟨h,u⟩ := s.live
    obtain ⟨t,mt,dom,c⟩ := pieces x ⟨h,(col h).mp u⟩
    have eq : (fun v => ∃ g, r.has (v,g)) = (fun v => ∃ g, t.has (v,g)) :=
      funext fun v => propext (dom v)
    rw [eq]
    exact (m t).mp mt x s (fun g => (col g).trans (c g))
  · intro mix
    refine ⟨fun J x s => ∃ t, M t ∧ (∀ v, J v ↔ ∃ h, t.has (v,h)) ∧
      ∀ h, s.has h ↔ t.has (x,h),?_⟩
    intro r
    constructor
    · exact fun u _ _ col => ⟨r,u,fun _ => Iff.rfl,col⟩
    · intro all
      exact mix (r := r) fun x live => all x ⟨fun h => r.has (x,h),live⟩ (fun _ => Iff.rfl)

/-- A dependent postcondition with one shared logical witness.
It is chosen before the existential that hides individual return values.
Different alternatives can have completely different supports. -/
theorem Triple.bind_cases {A : Type} {F : A → Value Loc → HProp Loc}
    {R : A → Value Loc → Value Loc → HProp Loc}
    (first : Triple P f (Alt fun a => Atom (F a)))
    (body : ∀ a x, (∃ h, F a x h) →
      Triple (UnitAtom (F a x)) (constVal x ;; g) (Atom (R a x))) :
    Triple P (f ;; g) (Alt fun a =>
      Atom fun y h => ∃ x, (∃ u, F a x u) ∧ R a x y h) := by
  apply first.bind
  apply Triple.alt
  intro a
  have t := (Triple.identity (Atom (F a))).bind_atom (body a)
  have eq : (CSL.ret id ;; g) = g := by
    funext x
    change (pure x >>= g) = _
    rw [pure_bind]
  rw [eq] at t
  exact t.weaken (fun _ m => ⟨a,m⟩)

/-- Even if the intermediate assertion does not factor without loss,
a particular continuation may tolerate all recombinations. This is
the exact test for allowing a cut with independent slice predicates.
The continuation is still checked as a whole group. -/
theorem factor_cut_iff :
    (∃ M : Ctx Loc, Triple P f M ∧ Triple M g Q ∧
      ∃ H : (Value Loc → Prop) → Value Loc → HCtx Loc,
        ∀ r : Cap Loc, M r ↔
          ∀ x (s : Group (Heap Loc)), (∀ h, s.has h ↔ r.has (x,h)) →
            H (fun v => ∃ h, r.has (v,h)) x s) ↔
    Triple P (f ;; g) Q ∧ Triple (recombine (Reach P f)) g Q := by
  constructor
  · rintro ⟨M,t,u,h⟩
    have closed := (factor_by_value_iff M).mp h
    exact ⟨t.bind u,u.strengthen fun _ a => closed (recombine_mono (reach_le t) a)⟩
  · rintro ⟨t,u⟩
    exact ⟨_,t.reach.weaken (to_recombine _),u,
      (factor_by_value_iff _).mpr (recombine_twice _)⟩

/-- A diagonal family requires at least one distinct, used parameter
value per heap group. This is a bound on information, not formula size.
It suffices that the cover be exact on the displayed two-column tables. -/
theorem diagonal_cover {I A : Type} (s : I → Group (Heap Loc))
    (distinct : ∀ i j, s i = s j → i = j) (M : A → Ctx Loc)
    (closed : ∀ a, recombine (M a) ⊢ᶜ M a) :
    let table := fun i j =>
      ((s i).image (fun h => (Value.int 0,h))).union ((s j).image (fun h => (Value.int 1,h)))
    (∀ i j, Alt M (table i j) ↔ s i = s j) →
      ∃ pick : I → A, (∀ i, M (pick i) (table i i)) ∧ ∀ i j, pick i = pick j → i = j := by
  intro table exactOn
  have support (i j : I) (v : Value Loc) :
      (∃ h, (table i j).has (v,h)) ↔ v = .int 0 ∨ v = .int 1 := by
    constructor
    · rintro ⟨_,(⟨_,_,e⟩|⟨_,_,e⟩)⟩
      · exact .inl (congrArg Prod.fst e)
      · exact .inr (congrArg Prod.fst e)
    · rintro (rfl|rfl)
      · obtain ⟨h,u⟩ := (s i).live
        exact ⟨h,.inl ⟨h,u,rfl⟩⟩
      · obtain ⟨h,u⟩ := (s j).live
        exact ⟨h,.inr ⟨h,u,rfl⟩⟩
  obtain ⟨pick,hit⟩ := Classical.axiomOfChoice fun i => (exactOn i i).mpr rfl
  refine ⟨pick,hit,?_⟩
  intro i j eq
  apply distinct i j
  apply (exactOn i j).mp
  refine ⟨pick i,closed _ ?_⟩
  intro x hx
  rcases (support i j x).mp hx with rfl | rfl
  · refine ⟨_,hit i,fun v => (support i j v).trans (support i i v).symm,?_⟩
    simp [table,Group.union,Group.image]
  · rw [eq]
    refine ⟨_,hit j,fun v => (support i j v).trans (support j j v).symm,?_⟩
    simp [table,Group.union,Group.image]

end
end CSL
