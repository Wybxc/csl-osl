import CSL.Cut
import CSL.Future
import CSL.Projection

/-! When does observation after f carry all the information needed
to obtain the observation after c? A decoder in this file is an
ordinary semantic computation, independent of the allocator. There
is no claim that its denotation is a generated program. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : Ctx Loc} {X Y : Collect Loc}
  {c f g : Comp Loc} {S : Collect Loc → Prop}

/-- Each requested result must follow from a *single* normal observation
or be an inherited fault. The reverse construction takes all consequences
of each observation, including the vacuous ones off the image. -/
theorem blind_factor_iff :
    (∃ g, Blind g ∧ ∀ X, S X → observe (extend c X) = observe (extend (f ;; g) X)) ↔
    ∀ X, S X → (observe (extend f X) none → observe (extend c X) none) ∧
      ∀ z, observe (extend c X) z →
        (z = none ∧ observe (extend f X) none) ∨
        ∃ y, observe (extend f X) (some y) ∧
          ∀ Y, S Y → observe (extend f Y) (some y) → observe (extend c Y) z := by
  constructor
  · rintro ⟨g,d,e⟩ X s
    rw [e X s,extend_seq,d.observe_bind]
    constructor
    · exact fun b => (Outcome.bind_mem ..).mpr (.inl ⟨rfl,b⟩)
    intro z m
    rcases (Outcome.bind_mem ..).mp m with bad|⟨y,h,t⟩
    · exact .inl bad
    refine .inr ⟨y,h,?_⟩
    intro Y u v
    rw [e Y u,extend_seq,d.observe_bind]
    exact (Outcome.bind_mem ..).mpr (.inr ⟨y,v,t⟩)
  · intro ok
    let g : Comp Loc := fun y _ z =>
      ∀ Y, S Y → observe (extend f Y) (some y) → observe (extend c Y) z
    have d : Blind g := fun _ _ _ => rfl
    refine ⟨g,d,?_⟩
    intro X h
    rw [extend_seq,d.observe_bind]
    funext z; apply propext
    rw [Outcome.bind_mem]
    refine ⟨(ok X h).2 z,?_⟩
    rintro (⟨rfl,b⟩|⟨_,m,t⟩)
    · exact (ok X h).1 b
    · exact t X h m

theorem observe_or (c : Comp Loc) (X Y : Collect Loc) (z) :
    observe (extend c (fun a w => X a w ∨ Y a w)) z ↔
      observe (extend c X) z ∨ observe (extend c Y) z := by
  simp only [observe,extend_apply,Outcome.bind_mem]
  constructor
  · rintro ⟨a,⟨e,u|v⟩|⟨x,(m|n),t⟩⟩
    · exact .inl ⟨a,.inl ⟨e,u⟩⟩
    · exact .inr ⟨a,.inl ⟨e,v⟩⟩
    · exact .inl ⟨a,.inr ⟨x,m,t⟩⟩
    · exact .inr ⟨a,.inr ⟨x,n,t⟩⟩
  · rintro (⟨a,⟨e,v⟩|⟨x,m,t⟩⟩|⟨a,⟨e,v⟩|⟨x,m,t⟩⟩)
    · exact ⟨a,.inl ⟨e,.inl v⟩⟩
    · exact ⟨a,.inr ⟨x,.inl m,t⟩⟩
    · exact ⟨a,.inl ⟨e,.inr v⟩⟩
    · exact ⟨a,.inr ⟨x,.inr m,t⟩⟩

/-- Equality alone determines inclusion on a union-closed domain. -/
private theorem transfer (eq : ∀ A, S A → ∀ B, S B →
    observe (extend f A) = observe (extend f B) → observe (extend c A) = observe (extend c B))
    (u : S (fun a w => X a w ∨ Y a w)) (v : S Y)
    (sub : ∀ z, observe (extend f X) z → observe (extend f Y) z) :
    ∀ z, observe (extend c X) z → observe (extend c Y) z := by
  have e := eq _ u _ v (by
    funext z; apply propext; rw [observe_or]; exact or_iff_right_of_imp (sub z))
  intro z k
  rw [← e,observe_or]
  exact .inl k

private theorem isolated (c : Comp Loc) (z) :
    observe (extend c (fun _ w => w = none)) z ↔ z = none := by
  rw [((extend_iff _).mp ⟨c,rfl⟩).2.2]
  exact ⟨fun ⟨_,h⟩ => h,fun m => ⟨.allFree,m⟩⟩

/-- On all collections, a decoder of the visible outcome exists
precisely when a blind semantic suffix recovers the *indexed* arrow.
The decoder need not be assumed to preserve unions. -/
theorem factor_on_all :
    (∀ X Y, observe (extend f X) = observe (extend f Y) →
      observe (extend c X) = observe (extend c Y)) ↔
    ∃ g, Blind g ∧ c = f ;; g := by
  constructor
  · intro e
    have sub {X Y : Collect Loc} := transfer (S := fun _ => True) (X := X) (Y := Y)
      (f := f) (c := c) (fun A _ B _ => e A B) trivial trivial
    have factor : ∃ g, Blind g ∧ ∀ X, True →
        observe (extend c X) = observe (extend (f ;; g) X) := by
      apply blind_factor_iff.mpr
      intro X _
      constructor
      · intro bad
        let F : Collect Loc := fun _ w => w = none
        apply sub (X := F) _ none ((isolated c _).mpr rfl)
        intro z k
        rw [(isolated f z).mp k]; exact bad
      intro z k
      by_cases prop : z = none ∧ observe (extend f X) none
      · exact .inl prop
      right
      let J := {Y : Collect Loc // ¬ observe (extend c Y) z}
      let Y : Collect Loc := fun a w => ∃ j : J, j.val a w
      have miss : ¬ observe (extend c Y) z := by
        intro m
        obtain ⟨j,d⟩ := (observe_union c (fun j : J => j.val) z).mp m
        exact j.property d
      apply Classical.byContradiction
      intro no
      apply miss (sub (X := X) _ _ k)
      intro w m
      apply (observe_union f (fun j : J => j.val) w).mpr
      cases w with
      | none =>
        refine ⟨⟨fun _ v => v = none,fun h => prop ⟨(isolated c _).mp h,m⟩⟩,?_⟩
        exact (isolated f _).mpr rfl
      | some y =>
        apply Classical.byContradiction
        intro none
        refine no ⟨y,m,?_⟩
        intro Z _ hit
        exact Classical.byContradiction fun b => none ⟨⟨Z,b⟩,hit⟩
    obtain ⟨g,d,m⟩ := factor
    refine ⟨g,d,?_⟩
    funext x a
    simpa only [observe_fixed_one] using m (fixed a (Group.one x)) trivial
  · rintro ⟨g,d,rfl⟩ X Y e
    rw [extend_seq,extend_seq,d.observe_bind,d.observe_bind,e]

/-- A visible fusion is exactly a nonempty union of actual families.
In the forward direction restriction retains the actual policy of
each row and is allowed to use the same occurrence more than once. -/
theorem sat_fusion_iff :
    Sat (observe X) (Fusion P) ↔
      ∃ (I : Type) (_ : Nonempty I) (U : I → Collect Loc),
        (∀ i, Sat (observe (U i)) P) ∧ X = fun a z => ∃ i, U i a z := by
  constructor
  · rintro ⟨r,h,I,ne,p⟩
    letI : Nonempty I := ne
    obtain ⟨U,e,u⟩ := (sat_sumOf_iff X (fun _ : I => P)).mp ⟨r,h,p⟩
    exact ⟨I,ne,U,u,e⟩
  · rintro ⟨I,ne,U,p,e⟩
    letI : Nonempty I := ne
    obtain ⟨r,h,u⟩ := (sat_sumOf_iff X (fun _ : I => P)).mpr ⟨U,e,p⟩
    exact ⟨r,h,I,ne,u⟩

private theorem fusion_agreement
    (h : ∀ X, Sat (observe X) P → observe (extend c X) = observe (extend g X))
    (m : Sat (observe X) (Fusion P)) :
    observe (extend c X) = observe (extend g X) := by
  obtain ⟨I,_,U,p,rfl⟩ := sat_fusion_iff.mp m
  funext z; apply propext
  rw [observe_union,observe_union]
  exact exists_congr fun i => by rw [h _ (p i)]

/-- Compare observations on any domain containing the nonempty unions
of the allowed inputs. The common decoder then works on all inputs
of the original domain, including those on which c fails. -/
theorem factor_from_unions {T : Collect Loc → Prop}
    (valid : ∀ X, S X → Sat (observe (extend f X)) (fun _ => True))
    (closed : ∀ I : Type, Nonempty I → ∀ U : I → Collect Loc, (∀ i, S (U i)) →
      T (fun a z => ∃ i, U i a z))
    (eq : ∀ X, T X → ∀ Y, T Y → observe (extend f X) = observe (extend f Y) →
      observe (extend c X) = observe (extend c Y)) :
    ∃ g, Blind g ∧ ∀ X, S X → observe (extend c X) = observe (extend (f ;; g) X) := by
  apply blind_factor_iff.mpr
  intro X p
  obtain ⟨r,s,_⟩ := valid X p
  refine ⟨fun m => (s.safe m).elim,?_⟩
  intro z k
  right
  let I := {Y : Collect Loc // S Y ∧ ¬ observe (extend c Y) z}
  let U (i : I) := i.val
  let Y : Collect Loc := fun a w => ∃ i, U i a w
  apply Classical.byContradiction
  intro no
  have cover (w) (m : observe (extend f X) w) : observe (extend f Y) w := by
    cases w with
    | none => exact (s.safe m).elim
    | some y =>
      apply (observe_union f U _).mpr
      apply Classical.byContradiction
      intro lost
      exact no ⟨y,m,fun Z q h => Classical.byContradiction fun b => lost ⟨⟨Z,q,b⟩,h⟩⟩
  have ne : Nonempty I := by
    obtain ⟨w,m⟩ := r.live
    obtain ⟨i,_⟩ := (observe_union f U _).mp (cover _ ((s.mem w).mpr m))
    exact ⟨i⟩
  have u : T Y :=
    closed I ne U (fun i => i.property.1)
  let V (i : Option I) := i.elim X U
  have v : T (fun a w => X a w ∨ Y a w) := by
    have e : (fun a w => X a w ∨ Y a w) = (fun a w => ∃ i, V i a w) := by
      funext a w; apply propext
      constructor
      · exact fun h => h.elim (fun m => ⟨none,m⟩) (fun ⟨i,m⟩ => ⟨some i,m⟩)
      · rintro ⟨(_|i),m⟩
        · exact .inl m
        · exact .inr ⟨i,m⟩
    rw [e]
    apply closed _ inferInstance V
    rintro (_|i)
    · exact p
    · exact i.property.1
  obtain ⟨i,b⟩ := (observe_union c U z).mp
    (transfer (S := T) (X := X) (Y := Y) eq v u cover z k)
  exact i.property.2 b

/-- For a valid first stage, testing equality on the existing Fusion
of the precondition is necessary and sufficient. This conclusion
matches complete *visible* outcomes on P. It does not identify the
original policy placement of those outcomes. -/
theorem factor_on_fusion (valid : Triple P f (fun _ => True)) :
    (∀ X, Sat (observe X) (Fusion P) → ∀ Y, Sat (observe Y) (Fusion P) →
      observe (extend f X) = observe (extend f Y) →
      observe (extend c X) = observe (extend c Y)) ↔
    ∃ g, Blind g ∧ ∀ X, Sat (observe X) P →
      observe (extend c X) = observe (extend (f ;; g) X) := by
  constructor
  · intro eq
    exact factor_from_unions (S := fun Z => Sat (observe Z) P)
      (T := fun Z => Sat (observe Z) (Fusion P)) valid
      (fun I ne U h => sat_fusion_iff.mpr ⟨I,ne,U,h,rfl⟩) eq
  · rintro ⟨g,d,h⟩ X p Y q e
    rw [fusion_agreement h p,fusion_agreement h q,extend_seq,extend_seq,
      d.observe_bind,d.observe_bind,e]

end
end CSL
