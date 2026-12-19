import CSL.PublicCut
import CSL.Projection
import CSL.Snapshot

/-! A single, short-lived binding. The program still uses the public
HOAS constructors. The postcondition on an explicit pair can keep the
argument until it has checked the relation, then forget it. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {f : Comp Loc}

/-- A closed monadic let has one public unary implementation of its
body, valid for every producer. Rebinding matters because a host
callback might otherwise refer to a different lexical level. -/
theorem closed_let (k : Var → Expr Loc) :
    ∃ b : Var → Expr Loc, ∀ e : Expr Loc, (letIn e k).run = e.run ;; fromInput b := by
  simp only [Expr.run,letIn,bindAt,Raw.let_run]
  generalize k _ = body
  obtain ⟨build,h⟩ := rebind_generated (body.generated 1)
  refine ⟨fun x => letIn unit (fun u => build (fun j => if j = 0 then x else u)),?_⟩
  intro e
  apply congrArg (seq _)
  funext ⟨w,g⟩
  simp only [input,fromInput,letIn,bindAt,unit,Raw.let_val]
  congr 1
  symm
  apply h
  intro ρ' agree i
  by_cases a : i = 0
  · simp [var,a,agree 0 (by decide)]
  · simp [var,a,agree 1 (by decide)]

theorem wp_hide (k : Var → Expr Loc) (Q : Ctx Loc) :
    wp (fromInput fun x => [heap| (x,{k x})])
      (wp (fromInput fun z => [heap| Snd z]) Q) = wp (fromInput k) Q := by
  rw [wp_bind_of_blind (project_blind false),project_after_pair]
  rfl

/-- A temporary logical relation between the current argument, result
and *new* heap is sufficient and conservative for one public cut.
Hiding the argument is a direct image of the full relation. -/
theorem cut_iff_hidden (k : Var → Expr Loc) :
    HasCut P f (fromInput k) Q ↔
    ∃ M R : Ctx Loc,
      Triple P f M ∧ Triple M (fromInput fun x => [heap| (x,{k x})]) R ∧
      Triple R (fromInput fun z => [heap| Snd z]) Q := by
  rw [cut_iff_wp,← wp_hide]
  constructor
  · intro t
    exact ⟨_,_,t,triple_iff_wp.mpr (fun _ h => h),triple_iff_wp.mpr (fun _ h => h)⟩
  · rintro ⟨M,R,t,u,v⟩
    exact t.weaken (triple_iff_wp.mp (u.weaken (triple_iff_wp.mp v)))

/-- A deterministic relabeling acts on a postcondition by direct image.
It need only be total on the actual input rows. -/
theorem wp_image {g : Comp Loc} {r : Cap Loc} (p : Row Loc → Row Loc)
    (acts : ∀ x, r.has x → ∀ a z, g x a z ↔ z = some (p x)) :
    wp g Q r ↔ Q (r.image p) := by
  have t : Triple (Atom (Function.curry r.has)) g (Atom (Function.curry (r.image p).has)) := by
    apply Triple.image p
    · intro s h
      rw [atom_has] at h; subst s
      exact fun x => acts x
    · intro s h; rw [atom_has] at h; subst s; exact atom_has.mpr rfl
  constructor
  · intro u
    obtain ⟨s,h,m⟩ := t.run (spread_sees r) (atom_has.mpr rfl)
    rw [atom_has] at m; subst s
    exact (sat_iff h _).mp (wp_iff.mp u _ (spread_sees r))
  · exact fun u => t.weaken (by intro s h; rw [atom_has] at h; subst s; exact u)

/-- The last triple of cut_iff_hidden is a pure forgetting condition.
On actual pairs it retains exactly the new heap. No behavior of the
metalanguage projection on nonpairs is observable. They fault. -/
theorem wp_snd_iff (drop : Value Loc → Value Loc)
    (snd : ∀ x y, drop (.pair x y) = y) (r : Cap Loc) :
    wp (fromInput fun z => [heap| Snd z]) Q r ↔
      Upper (Atom fun v _ => ∃ x y, v = .pair x y) r ∧
      Q (r.image fun z => (drop z.1,z.2)) := by
  let g : Comp Loc := fromInput fun z => [heap| Snd z]
  have go (ok : Upper (Atom fun v _ => ∃ x y, v = .pair x y) r) :
      wp g Q r ↔ Q (r.image fun z => (drop z.1,z.2)) := by
    apply wp_image
    rintro ⟨v,h⟩ m a z
    obtain ⟨x,y,e⟩ := upper_atom.mp ok m
    change v = .pair x y at e
    subst v
    change (Raw.project false (Raw.val (.pair x y))).run _ _ _ ↔
      z = some (drop (.pair x y),h)
    rw [Raw.project_pair,snd]; rfl
  constructor
  · intro t
    have ok : Upper (Atom fun v _ => ∃ x y, v = .pair x y) r := by
      obtain ⟨s,h,_⟩ := wp_iff.mp t _ (spread_sees r)
      apply upper_atom.mpr
      rintro ⟨v,u⟩ m
      apply Classical.byContradiction; intro bad
      apply step_safe h (a := .allFree) (x := (v,u)) ⟨_,m,rfl⟩
      change (Raw.project false (Raw.val v)).run _ _ _
      change ¬ ∃ x y, v = .pair x y at bad
      unfold Raw.project
      rw [Raw.let_val]
      cases v <;> first | exact False.elim (bad ⟨_,_,rfl⟩) | rfl
    exact ⟨ok,(go ok).mp t⟩
  · exact fun h => (go h.1).mpr h.2

end
end CSL.HeapLang
