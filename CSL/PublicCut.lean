import CSL.Bind

/-! What must a public cut convey? Start with the existing, unrestricted
group predicates. The weakest public precondition is uniquely determined
by the ordinary triple theory. No coordinate is added to either endpoint. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q M : Ctx Loc} {f g : Comp Loc}

/-- Includes safety and collective progress. At a visible group this tests
every valid placement of its rows into policy components. -/
def wp (c : Comp Loc) (Q : Ctx Loc) : Ctx Loc :=
  fun r => Triple (Atom (Function.curry r.has)) c Q

theorem triple_iff_wp : Triple P g Q ↔ P ⊢ᶜ wp g Q :=
  Triple.on_groups.trans ⟨fun t _ => t _,fun t _ p => t p⟩

theorem wp_iff {r : Cap Loc} :
    wp g Q r ↔ ∀ X, Sees X r → Sat (observe (extend g X)) Q := by
  constructor
  · exact fun t _ k => t _ ⟨r,k,atom_has.mpr rfl⟩
  · rintro t X ⟨s,m,u⟩
    rw [atom_has] at u
    subst s
    exact t X m

theorem wp_unique {W : Ctx Loc}
    (h : ∀ A, Triple A g Q ↔ A ⊢ᶜ W) : W = wp g Q := by
  funext r
  apply propext
  exact ⟨fun m => triple_iff_wp.mp ((h W).mpr (fun _ e => e)) m,
    fun m => (h (wp g Q)).mp (triple_iff_wp.mpr (fun _ e => e)) m⟩

/-- The exact test for availability of an ordinary intermediate
assertion. The left call need only meet the maximal admissible group
predicate of the suffix. -/
theorem cut_iff_wp : HasCut P f g Q ↔ Triple P f (wp g Q) := by
  constructor
  · rintro ⟨M,t,u⟩
    exact t.weaken (triple_iff_wp.mp u)
  · exact fun h => ⟨_,h,triple_iff_wp.mpr fun _ e => e⟩

/-- The strongest public output alone forgets invalid executions.
One validity bit is enough to recover every ordinary postcondition. -/
theorem triple_iff_reach :
    Triple P f Q ↔ Triple P f (fun _ => True) ∧ Reach P f ⊢ᶜ Q := by
  constructor
  · exact fun t => ⟨t.weaken (fun _ _ => trivial),reach_le t⟩
  · rintro ⟨t,u⟩ X h
    obtain ⟨r,m,_⟩ := t X h
    exact ⟨r,m,u ⟨X,h,m⟩⟩

theorem cut_iff_extremes :
    HasCut P f g Q ↔ Triple P f (fun _ => True) ∧ Reach P f ⊢ᶜ wp g Q := by
  rw [cut_iff_wp,triple_iff_reach]

/-- Any summary adequate even for a single cut after f must determine
this weakest precondition of g. The identity prefix suffices to test it. -/
theorem cut_id_iff : HasCut P (CSL.ret id) g Q ↔ Triple P g Q := by
  constructor
  · rintro ⟨M,t,u⟩
    have e : (CSL.ret id ;; g) = g := by
      funext x; change (pure x >>= g) = g x; rw [pure_bind]
    exact e ▸ t.bind u
  · exact fun t => ⟨_,Triple.identity _,t⟩

/-- Equality of postcondition transformers is precisely interchangeability
in every one-cut rule, allowing replacement on either side. -/
theorem wp_eq_iff_cuts :
    wp f = wp g ↔
      (∀ (P Q : Ctx Loc) (k : Comp Loc), HasCut P k f Q ↔ HasCut P k g Q) ∧
      (∀ (P Q : Ctx Loc) (k : Comp Loc), HasCut P f k Q ↔ HasCut P g k Q) := by
  constructor
  · intro e
    constructor <;> intro P Q k <;> rw [cut_iff_wp,cut_iff_wp]
    · rw [e]
    · rw [triple_iff_wp,triple_iff_wp,e]
  · rintro ⟨h,_⟩
    funext Q
    exact (wp_unique (g := f) (Q := Q) (W := wp g Q) fun P => by
      rw [← cut_id_iff,h,cut_id_iff,triple_iff_wp]).symm

theorem wp_bind : wp f (wp g Q) ⊢ᶜ wp (f ;; g) Q := by
  intro r m
  exact (cut_iff.mp (cut_iff_wp.mpr m)).1

theorem wp_bind_of_blind (b : Blind g) : wp f (wp g Q) = wp (f ;; g) Q := by
  funext r
  exact propext ⟨fun h => wp_bind h, fun t =>
    cut_iff_wp.mp (Triple.cut_of_blind t b)⟩

end
end CSL
