import CSL.Footprints
import CSL.BoundsCut

/-! At a public entry, an implementation can be unspecified on rows
where some policy may fault. What must hold to compose such partial
descriptions? The tests below use ordinary contracts via
boundedBy_iff_fallback. They make no progress demand on a silent call. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : Ctx Loc} {W : Value Loc → HProp Loc}
  {f g u v : Comp Loc} {x : Row Loc}

theorem bound_at_row :
    BoundedBy (AtRow x) f W ↔ (∀ a, ¬ f x a none) ∧
      ∀ a y, f x a (some y) → row W y := by
  constructor
  · intro h
    have b := h (r := Group.one x) (fun _ => Iff.rfl) (x := x) rfl
    constructor
    · intro a p; obtain ⟨_,e,_⟩ := b a none p; cases e
    · intro a y p; obtain ⟨_,e,w⟩ := b a _ p; cases Option.some.inj e; exact w
  · rintro ⟨ok,h⟩ r m z l a b e
    have k : z = x := (m _).mp l
    subst z
    cases b with
    | none => exact False.elim (ok a e)
    | some y => exact ⟨y,rfl,h a y e⟩

/-- Exactly the domain on which *every* completion with the same
partial behavior is safe. Changing an already unsafe row can expose a
fault at a new policy while preserving all its original normal exits. -/
theorem guaranteed_safe_iff :
    (∀ v, Refines v g → Refines g v → ∀ a, ¬ (f ;; v) x a none) ↔
      BoundedBy (AtRow x) f (fun w h => ∀ b, ¬ g (w,h) b none) := by
  rw [bound_at_row]
  constructor
  · intro t
    have safe := t _ (Refines.refl _) (Refines.refl _)
    refine ⟨fun a bad => safe a (seq_fault.mpr (.inl bad)),?_⟩
    intro a y hit b bad
    let k : Comp Loc := fun r c z => g r c z ∨ (z = none ∧ ∃ d, g r d none)
    have keep : Refines k g := by
      intro r ok
      funext c z; apply propext
      refine ⟨?_,Or.inl⟩
      rintro (p|⟨_,d,w⟩)
      · exact p
      · exact False.elim (ok d w)
    have back : Refines g k := fun r ok =>
      (keep r (fun c p => ok c (.inl p))).symm
    exact t _ keep back a
      (seq_fault.mpr (.inr ⟨y,hit,.inr ⟨rfl,b,bad⟩⟩))
  · rintro ⟨first,last⟩ v r _ a bad
    rw [seq_fault] at bad
    rcases bad with p|⟨y,h,k⟩
    · exact first a p
    · rw [r y (last a y h)] at k
      exact last a y h a k

/-- On this domain complete policy-indexed behavior agrees. This
assertion includes equality of two empty outcomes. -/
theorem Refines.seq_at (l : Refines u f) (r : Refines v g)
    (ok : BoundedBy (AtRow x) f (fun w h => ∀ b, ¬ g (w,h) b none)) :
    (u ;; v) x = (f ;; g) x := by
  obtain ⟨first,last⟩ := bound_at_row.mp ok
  funext a z; apply propext
  simp only [CSL.seq,extend_apply,Outcome.bind_mem,l x first]
  apply or_congr Iff.rfl
  apply exists_congr; intro y
  apply and_congr_right; intro m
  rw [r y (last a y m)]

/-- Precise assumption for preserving substitution at this particular
pair of reference computations, with arbitrary semantic replacements.
No constraint on a pair already unsafe at the initial row is needed. -/
theorem refinement_bind_iff :
    (∀ u v, Refines u f → Refines v g → Refines (u ;; v) (f ;; g)) ↔
    ∀ x, (∀ a, ¬ (f ;; g) x a none) →
      BoundedBy (AtRow x) f (fun w h => ∀ b, ¬ g (w,h) b none) := by
  constructor
  · intro t x ok
    apply guaranteed_safe_iff.mp
    intro v r _
    rw [t f v (Refines.refl _) r x ok]
    exact ok
  · intro h u v l r x ok
    exact l.seq_at r (h x ok)

/-- For generated programs the domain test loses no safe input.
Any fault after a reachable exit can be realized at allFree. -/
theorem Prog.safe_bind_iff (p : Prog f) (q : Prog g) :
    (∀ a, ¬ (f ;; g) x a none) ↔
    BoundedBy (AtRow x) f (fun w h => ∀ b, ¬ g (w,h) b none) :=
  ⟨(refinement_bind_iff.mp (fun _ _ l r => l.seq r p q)) x,
    fun h => guaranteed_safe_iff.mpr h _ (Refines.refl _) (Refines.refl _)⟩

/-- One and the same completion must be safe on all the requested
inputs. At each policy the source of a required intermediate row may
differ. Only rows reached at *every* policy must already be safe.
The witness can retain all the original normal exits. -/
theorem possible_safe_iff (D : Row Loc → Prop) :
    (∃ v, Refines v g ∧ Refines g v ∧ ∀ x, D x → ∀ a, ¬ (f ;; v) x a none) ↔
    (∀ x, D x → ∀ a, ¬ f x a none) ∧
      ∀ y, (∀ a, ∃ x, D x ∧ f x a (some y)) → ∀ b, ¬ g y b none := by
  constructor
  · rintro ⟨v,_,back,ok⟩
    refine ⟨fun x m a p => ok x m a (seq_fault.mpr (.inl p)),?_⟩
    intro y every
    have good (a) : ¬ v y a none := by
      obtain ⟨x,m,h⟩ := every a
      exact fun p => ok x m a (seq_fault.mpr (.inr ⟨_,h,p⟩))
    rw [back y good]; exact good
  · rintro ⟨first,last⟩
    let k : Comp Loc := fun y a z => match z with
      | some w => g y a (some w)
      | none => (∃ b, g y b none) ∧ ¬ ∃ x, D x ∧ f x a (some y)
    have keep : Refines k g := by
      intro y ok
      funext b z
      cases z with
      | some _ => rfl
      | none =>
        apply propext
        exact ⟨fun ⟨⟨c,t⟩,_⟩ => (ok c t).elim,fun h => (ok b h).elim⟩
    refine ⟨k,keep,?_,?_⟩
    · intro y ok
      symm; apply keep
      intro a h
      exact last y (fun b => Classical.byContradiction fun miss =>
        ok b ⟨⟨a,h⟩,miss⟩) a h
    · intro x m a bad
      rcases seq_fault.mp bad with p|⟨y,h,t⟩
      · exact first x m a p
      · exact t.2 ⟨x,m,h⟩

theorem possible_at_row :
    (∃ v, Refines v g ∧ Refines g v ∧ ∀ a, ¬ (f ;; v) x a none) ↔
      (∀ a, ¬ f x a none) ∧ ∀ y, (∀ a, f x a (some y)) → ∀ b, ¬ g y b none := by
  simpa using (possible_safe_iff (f := f) (g := g) (fun y => y = x))

/-- Exact partial behaviors determine the partial behavior of the
composite under all raw completions precisely when the two safety
tests agree. Once safety is fixed, no further exit test is needed. -/
theorem equivalent_bind_iff :
    (∀ u v, (Refines u f ∧ Refines f u) → (Refines v g ∧ Refines g v) →
      Refines (u ;; v) (f ;; g) ∧ Refines (f ;; g) (u ;; v)) ↔
    ∀ x, (∀ a, ¬ f x a none) →
      (∀ y, (∀ a, f x a (some y)) → ∀ b, ¬ g y b none) →
      ∀ a y, f x a (some y) → ∀ b, ¬ g y b none := by
  constructor
  · intro all x safe ok
    obtain ⟨w,h,j,k⟩ := (possible_at_row (f := f) (g := g) (x := x)).mpr ⟨safe,ok⟩
    have same := fun v l r => all f v ⟨.refl _,.refl _⟩ ⟨l,r⟩
    have fixed : ∀ a, ¬ (f ;; g) x a none := by rw [(same w h j).2 x k]; exact k
    have upper := (guaranteed_safe_iff (f := f) (g := g) (x := x)).mp
      (fun v l r => by rw [(same v l r).1 x fixed]; exact fixed)
    exact (bound_at_row.mp upper).2
  · rintro rule u v ⟨l,l'⟩ ⟨r,r'⟩
    have agree (x) (w) (a : Refines w g) (b : Refines g w) (ok : ∀ c, ¬ (f ;; w) x c none) :
        (u ;; v) x = (f ;; g) x := by
      obtain ⟨i,j⟩ := possible_at_row.mp ⟨w,a,b,ok⟩
      exact l.seq_at r (bound_at_row.mpr ⟨i,rule x i j⟩)
    constructor
    · exact fun x => agree x g (.refl _) (.refl _)
    · intro x ok
      have s : ∀ a, ¬ u x a none := fun a p => ok a (seq_fault.mpr (.inl p))
      symm; apply agree x v r r'
      change ∀ a, ¬ extend v (f x) a none
      rw [l' x s]; exact ok

/-- On generated computations mutual substitution is precisely equality
of their minimal safe domains and of the indexed replies on those heaps.
Both inclusions are needed to distinguish an enlarged safe domain. -/
theorem interchangeable_iff_minimal (p : Prog f) (q : Prog g) :
    (Refines f g ∧ Refines g f) ↔
    ∀ w, let F := fun h => ∀ a, ¬ f (w,h) a none
         let G := fun h => ∀ a, ¬ g (w,h) a none
         minimal F = minimal G ∧ ∀ h, minimal F h → f (w,h) = g (w,h) := by
  constructor
  · rintro ⟨l,r⟩ w F G
    have same : F = G := by
      funext h; apply propext
      constructor
      · intro a; change ∀ b, ¬ g (w,h) b none; rw [r _ a]; exact a
      · intro a; change ∀ b, ¬ f (w,h) b none; rw [l _ a]; exact a
    exact ⟨congrArg minimal same,fun h m => (r _ m.1).symm⟩
  · intro h
    constructor
    · apply (refines_on_footprints q p).mpr
      intro w u m
      exact (h w).2 u (by rw [(h w).1]; exact m)
    · exact (refines_on_footprints p q).mpr (fun w u m => ((h w).2 u m).symm)

end
end CSL
