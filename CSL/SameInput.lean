import CSL.PublicCut
import CSL.Scope
import CSL.Refinement

/-! Substitution in one arm of a choice. Both arms use the same
indexed input, even though the contract only sees their union.
The two ordinary Boolean replies below let a client check alignment. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {c d f g : Comp Loc}

theorem observe_either (c d : Comp Loc) (X : Collect Loc) (z) :
    observe (extend (either c d) X) z ↔
      observe (extend c X) z ∨ observe (extend d X) z := by
  simp only [observe,extend_apply,Outcome.bind_mem,either_eval]
  constructor
  · rintro ⟨a,p|⟨x,h,u|v⟩⟩
    · exact .inl ⟨a,.inl p⟩
    · exact .inl ⟨a,.inr ⟨x,h,u⟩⟩
    · exact .inr ⟨a,.inr ⟨x,h,v⟩⟩
  · rintro (⟨a,p|⟨x,h,u⟩⟩|⟨a,p|⟨x,h,v⟩⟩)
    · exact ⟨a,.inl p⟩
    · exact ⟨a,.inr ⟨x,h,.inl u⟩⟩
    · exact ⟨a,.inl p⟩
    · exact ⟨a,.inr ⟨x,h,.inr v⟩⟩

/-- The complete value and heap contributions must agree after
dropping the branch bit. -/
def sameReplies : Ctx Loc := fun r => ∀ y : Row Loc,
  r.has (.pair (.bool false) y.1,y.2) ↔ r.has (.pair (.bool true) y.1,y.2)

/-- This postcondition only compares ordinary lower-of-upper tests
at a fixed value and a heap assertion. -/
theorem sameReplies_iff {r : Cap Loc} :
    sameReplies r ↔ ∀ (w : Value Loc) (F : HProp Loc),
      (Lower (Upper (Atom fun v h => v = .pair (.bool false) w ∧ F h)) r ↔
       Lower (Upper (Atom fun v h => v = .pair (.bool true) w ∧ F h)) r) := by
  have hit (b : Bool) (w : Value Loc) (F : HProp Loc) :
      Lower (Upper (Atom fun v h => v = .pair (.bool b) w ∧ F h)) r ↔
        ∃ h, r.has (.pair (.bool b) w,h) ∧ F h := by
    rw [lower_upper_atom]
    simp only [row,Prod.exists]
    constructor
    · rintro ⟨_,h,m,rfl,u⟩; exact ⟨h,m,u⟩
    · rintro ⟨h,m,u⟩; exact ⟨_,h,m,rfl,u⟩
  simp only [hit]
  constructor
  · intro a w F
    exact exists_congr (fun h => and_congr (a (w,h)) Iff.rfl)
  · rintro a ⟨w,h⟩
    simpa using a w (fun u => u = h)

theorem fromInput_choose (u v : Var → Expr Loc) :
    fromInput (fun x => choose (u x) (v x)) = either (fromInput u) (fromInput v) := by
  funext x a z
  apply propext; apply exists_congr; intro i; cases i <;> rfl

private theorem pair_bit (b : Bool) (k : Var → Expr Loc) :
    fromInput (fun x => pair (bool b) (k x)) =
      fromInput k ;; CSL.ret (Value.pair (.bool b)) := by
  funext x
  unfold fromInput pair bool input
  dsimp only
  simp only [Raw.binary,Raw.let_val,Raw.let_run]
  rfl

private theorem bit_fault (f : Comp Loc) (X : Collect Loc) (b : Bool) :
    observe (extend (f ;; CSL.ret (Value.pair (.bool b))) X) none ↔
      observe (extend f X) none := by
  rw [extend_seq]
  apply exists_congr
  intro a
  rw [extend_apply,Outcome.fault]
  refine ⟨?_,Or.inl⟩
  rintro (m|⟨_,_,m⟩)
  · exact m
  · cases m

private theorem bit_result (f : Comp Loc) (X : Collect Loc) (i j : Bool) (y : Row Loc) :
    observe (extend (f ;; CSL.ret (Value.pair (.bool i))) X) (some (.pair (.bool j) y.1,y.2)) ↔
      j = i ∧ observe (extend f X) (some y) := by
  rw [extend_seq]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨⟨v,l⟩,m,d⟩ := step.mp h
    change some (Value.pair (.bool j) y.1,y.2) = some (Value.pair (.bool i) v,l) at d
    obtain ⟨⟨e,rfl⟩,rfl⟩ := Prod.mk.inj (Option.some.inj d) |>.imp_left Value.pair.inj
    exact ⟨Value.bool.inj e,a,m⟩
  · rintro ⟨rfl,a,h⟩
    exact ⟨a,step.mpr ⟨y,h,rfl⟩⟩

private theorem unit_progress {X : Collect Loc} {r : Cap Loc} (p : Sees X r) :
    Sat (observe (extend (constVal .unit) X)) (fun _ => True) :=
  (Triple.ret (fun _ : Value Loc => Value.unit (Loc := Loc)) (P := fun _ => True) (fun _ _ => trivial)) X ⟨r,p,trivial⟩

/-- The independent unit branch gives the comparison a normal result
even when both clients are silent. Its result has no Boolean field. -/
theorem compare_replies
    (safe : ∀ X, Sat (observe X) P → ¬ observe (extend d X) none) :
    Triple P (either (c ;; CSL.ret (.pair (.bool false)))
      (either (constVal .unit) (d ;; CSL.ret (.pair (.bool true))))) sameReplies ↔
    ∀ X, Sat (observe X) P → observe (extend c X) = observe (extend d X) := by
  let test := either (c ;; CSL.ret (.pair (.bool false)))
    (either (constVal .unit) (d ;; CSL.ret (.pair (.bool true))))
  have bad (X : Collect Loc) : observe (extend test X) none ↔
      observe (extend c X) none ∨ observe (extend (constVal .unit) X) none ∨
      observe (extend d X) none := by
    unfold test; rw [observe_either,observe_either,bit_fault,bit_fault]
  have row (X : Collect Loc) (b : Bool) (y : Row Loc) :
      observe (extend test X) (some (.pair (.bool b) y.1,y.2)) ↔
        observe (extend (if b then d else c) X) (some y) := by
    have skip : ¬ observe (extend (constVal .unit) X) (some (.pair (.bool b) y.1,y.2)) := by
      rintro ⟨_,m⟩
      obtain ⟨_,_,e⟩ := step.mp m
      cases e
    unfold test; rw [observe_either,observe_either,bit_result,bit_result]
    cases b <;> simp [skip]
  constructor
  · intro t X p
    obtain ⟨r,h,m⟩ := t X p
    funext z; apply propext
    cases z with
    | none => exact iff_of_false (fun u => h.safe ((bad X).mpr (.inl u))) (safe X p)
    | some y =>
      exact (row X false y).symm.trans ((h.mem _).trans
        ((m y).trans ((h.mem _).symm.trans (row X true y))))
  · intro eq X p
    obtain ⟨r,h,_⟩ := unit_progress p.choose_spec.1
    obtain ⟨y,u⟩ := r.live
    have live : observe (extend test X) (some y) :=
      (observe_either ..).mpr (.inr ((observe_either ..).mpr (.inl ((h.mem _).mpr u))))
    refine ⟨⟨_,_,live⟩,⟨?_,fun _ => Iff.rfl⟩,?_⟩
    · rw [bad,eq X p]
      exact fun e => e.elim (safe X p) (fun t => t.elim h.safe (safe X p))
    · intro z
      exact (row X false z).trans ((Iff.of_eq (congrFun (eq X p) _)).trans (row X true z).symm)

theorem compare_branch (e k : Var → Expr Loc)
    (safe : ∀ X, Sat (observe X) P → ¬ observe (extend (fromInput e ;; fromInput k) X) none) :
    Triple P (either (g ;; fromInput fun x => pair (bool false) (k x))
      (fromInput fun x => choose unit (pair (bool true) (invoke k (e x))))) sameReplies ↔
    ∀ X, Sat (observe X) P → observe (extend (g ;; fromInput k) X) =
      observe (extend (fromInput e ;; fromInput k) X) := by
  rw [fromInput_choose,pair_bit,pair_bit,fromInput_invoke,← seq_assoc]
  exact compare_replies safe

/-- In any valid union the tested arm is safe, even when it is
not live. Matching it on the actual input leaves the union intact. -/
theorem replace_branch {k : Var → Expr Loc}
    (agree : ∀ k : Var → Expr Loc,
      (∀ X, Sat (observe X) P → ¬ observe (extend (f ;; fromInput k) X) none) →
      ∀ X, Sat (observe X) P →
        observe (extend (g ;; fromInput k) X) = observe (extend (f ;; fromInput k) X))
    (t : Triple P (either (f ;; fromInput k) d) Q) :
    Triple P (either (g ;; fromInput k) d) Q := by
  have safe (X) (p : Sat (observe X) P) : ¬ observe (extend (f ;; fromInput k) X) none := by
    obtain ⟨_,h,_⟩ := t X p
    exact fun e => h.safe ((observe_either ..).mpr (.inl e))
  intro X p
  have eq : observe (extend (either (g ;; fromInput k) d) X) =
      observe (extend (either (f ;; fromInput k) d) X) := by
    funext z; apply propext
    rw [observe_either,observe_either,agree k safe X p]
  rw [eq]; exact t X p

/-- Exact criterion for all public competing branches at this entrance.
The competitor can be chosen freely but it sees the same indexed input. -/
theorem choice_iff_same_input {e : Var → Expr Loc} :
    (∀ (k h : Var → Expr Loc) Q,
      Triple P (either (fromInput e ;; fromInput k) (fromInput h)) Q →
        Triple P (either (g ;; fromInput k) (fromInput h)) Q) ↔
    ∀ k : Var → Expr Loc,
      (∀ X, Sat (observe X) P → ¬ observe (extend (fromInput e ;; fromInput k) X) none) →
      ∀ X, Sat (observe X) P →
        observe (extend (g ;; fromInput k) X) =
          observe (extend (fromInput e ;; fromInput k) X) := by
  refine ⟨?_,fun a _ _ _ u => replace_branch a u⟩
  intro all k safe
  apply (compare_branch e k safe).mp
  apply all
  exact (compare_branch e k safe).mpr (fun _ _ => rfl)

/-- An existing public weakest precondition expresses the largest
rowwise safe domain. It includes rows with no normal result. -/
theorem wp_with_unit {r : Cap Loc} :
    wp (either (constVal .unit) f) (fun _ => True) r ↔
      ∀ x, r.has x → ∀ a, ¬ f x a none := by
  rw [wp_iff]
  constructor
  · intro t x hx a bad
    obtain ⟨_,h,_⟩ := t _ (spread_sees r)
    exact step_safe h (a := a) (x := x) ⟨x,hx,rfl⟩ ((either_eval ..).mpr (.inr bad))
  · intro safe X p
    obtain ⟨s,h,_⟩ := unit_progress p
    obtain ⟨y,hy⟩ := s.live
    have live : observe (extend (either (constVal .unit) f) X) (some y) :=
      (observe_either ..).mpr (.inl ((h.mem _).mpr hy))
    refine ⟨⟨_,_,live⟩,⟨?_,fun _ => Iff.rfl⟩,trivial⟩
    rw [observe_either]
    exact fun e => e.elim h.safe (safe_extend p (fun a x m => safe x (seen p m) a))

private theorem observe_one (c : Comp Loc) (x : Row Loc) (a : Allocator Loc) :
    observe (extend c (fixed a (Group.one x))) = c x a := by
  funext z; apply propext
  simp only [observe,extend_apply,Outcome.bind_mem,fixed,Group.one]
  constructor
  · rintro ⟨b,⟨_,_,_,_,bad⟩|⟨y,⟨rfl,u,rfl,m⟩,h⟩⟩
    · cases bad
    · cases Option.some.inj m; exact h
  · exact fun h => ⟨a,.inr ⟨x,⟨rfl,x,rfl,rfl⟩,h⟩⟩

/-- An upper atom lets the caller isolate any one admitted row, even
when more than one such row is available. -/
theorem compare_on_upper {φ : Value Loc → HProp Loc}
    (ok : ∀ x, row φ x → ∀ a, ¬ f x a none) :
    Triple (Upper (Atom φ))
      (either (g ;; CSL.ret (.pair (.bool false)))
        (either (constVal .unit) (f ;; CSL.ret (.pair (.bool true))))) sameReplies ↔
    ∀ x, row φ x → g x = f x := by
  have safe (X) (p : Sat (observe X) (Upper (Atom φ))) : ¬ observe (extend f X) none := by
    obtain ⟨_,h,t⟩ := p
    exact safe_extend h (fun a x m => ok x (upper_atom.mp t (seen h m)) a)
  rw [compare_replies safe]
  constructor
  · intro t x hx
    have m : Upper (Atom φ) (Group.one x) := upper_atom.mpr (by rintro _ rfl; exact hx)
    funext a
    have h := t _ ⟨_,fixed_sees a _,m⟩
    rw [observe_one,observe_one] at h
    exact h
  · rintro t X ⟨r,h,m⟩
    funext z; apply propext
    simp only [observe,extend_apply,Outcome.bind_mem]
    apply exists_congr; intro a
    apply or_congr Iff.rfl
    apply exists_congr; intro x
    apply and_congr_right; intro u
    rw [t x (upper_atom.mp m (seen h u))]

theorem compare_program (u e : Var → Expr Loc) :
    fromInput (fun x => choose (pair (bool false) (u x))
      (choose unit (pair (bool true) (e x)))) =
    either (fromInput u ;; CSL.ret (.pair (.bool false)))
      (either (constVal .unit) (fromInput e ;; CSL.ret (.pair (.bool true)))) := by
  rw [fromInput_choose,fromInput_choose,pair_bit,pair_bit]; rfl

/-- One finite comparison on the maximal safe domain reads off
pointwise agreement there. The reference and candidate can themselves
be infinitary. -/
theorem all_entries_test :
    Triple (wp (either (constVal .unit) f) (fun _ => True))
      (either (g ;; CSL.ret (.pair (.bool false)))
        (either (constVal .unit) (f ;; CSL.ret (.pair (.bool true))))) sameReplies ↔
    Refines g f := by
  have eq : wp (either (constVal .unit) f) (fun _ => True) =
      Upper (Atom fun v h => ∀ a, ¬ f (v,h) a none) := by
    funext r; apply propext; rw [wp_with_unit,upper_atom]
    exact ⟨fun m x p => m x p,fun m _ p => m p⟩
  rw [eq]
  exact compare_on_upper (fun _ m => m)

/-- Once the two producers agree at every uniformly safe input of
the reference, even arbitrary semantic suffixes and alternatives
preserve the implication. There is no restriction on their outputs. -/
theorem replace_at_entry (same : Refines g f)
    (t : Triple P (either (f ;; c) d) Q) : Triple P (either (g ;; c) d) Q := by
  apply t.congr
  intro r p x hx
  have ok (a) : ¬ f x a none := by
    intro bad
    obtain ⟨_,h,_⟩ := t _ ⟨r,spread_sees r,p⟩
    exact step_safe h (a := a) (x := x) ⟨x,hx,rfl⟩
      ((either_eval ..).mpr (.inl (seq_fault.mpr (.inl bad))))
  funext a z; apply propext
  rw [either_eval,either_eval,seq,seq,same x ok]

/-- Quantify over all public entrances at once. Only a finite wrapper
around the reference is needed for necessity. Neither safety nor liveness
is assumed of e. The tested contexts enter directly at the call. -/
theorem choice_at_all_entries {e : Var → Expr Loc} :
    (∀ P (k h : Var → Expr Loc) Q,
      Triple P (either (fromInput e ;; fromInput k) (fromInput h)) Q →
        Triple P (either (g ;; fromInput k) (fromInput h)) Q) ↔
    Refines g (fromInput e) := by
  refine ⟨?_,fun p _ _ _ _ t => replace_at_entry p t⟩
  intro all
  apply all_entries_test.mp
  have safe (X) (p : Sat (observe X)
      (wp (either (constVal .unit) (fromInput e)) (fun _ => True))) :
      ¬ observe (extend (fromInput e) X) none := by
    obtain ⟨r,h,t⟩ := p
    exact safe_extend h (fun a x m => wp_with_unit.mp t x (seen h m) a)
  rw [compare_replies safe]
  have id_run (c : Comp Loc) : (c ;; fromInput var) = c := by
    funext x; change (c x >>= pure) = c x; rw [bind_pure]
  have t := (choice_iff_same_input.mp (all _)) var (by rw [id_run]; exact safe)
  rw [id_run,id_run] at t
  exact t


/-- A preceding call may make rows and policies dependent. The same
criterion remains exact, even with arbitrary preceding public code. -/
theorem choice_after_prefix {e : Var → Expr Loc} :
    (∀ P (a k h : Var → Expr Loc) Q,
      Triple P (fromInput a ;; either (fromInput e ;; fromInput k) (fromInput h)) Q →
        Triple P (fromInput a ;; either (g ;; fromInput k) (fromInput h)) Q) ↔
    Refines g (fromInput e) := by
  constructor
  · intro sub
    apply choice_at_all_entries.mp
    intro P k h Q
    have id_l (c : Comp Loc) : (fromInput var ;; c) = c := by
      funext x
      change (pure x >>= c) = c x
      rw [pure_bind]
    have t := sub P var k h Q
    rw [id_l,id_l] at t
    exact t
  · intro sub P a k h Q t
    have right := (sub.seq (.refl _) (fromInput_prog e) (fromInput_prog k)).either
      (.refl (fromInput h))
    exact ((Refines.refl _).seq right (fromInput_prog a)
      (((fromInput_prog e).seq (fromInput_prog k)).either (fromInput_prog h))).triple t

/-- Any relation preserving observations and closed under two simple
public operations has to imply Refines on public programs. Sufficiency
also holds for input selection, prefixes and iteration by construction. -/
theorem refinement_maximal (R : Comp Loc → Comp Loc → Prop)
    (read : ∀ {u v}, R u v → ∀ P Q, Triple P v Q → Triple P u Q)
    (post : ∀ {u v}, R u v → ∀ k : Var → Expr Loc, R (u ;; fromInput k) (v ;; fromInput k))
    (arm : ∀ {u v}, R u v → ∀ h : Var → Expr Loc,
      R (either u (fromInput h)) (either v (fromInput h)))
    {e : Var → Expr Loc} (h : R g (fromInput e)) : Refines g (fromInput e) :=
  choice_at_all_entries.mp (fun P k a Q => read (arm (post h k) a) P Q)


/-- The complete test can be stated with public expressions, atoms and
ordinary triples. The row predicate need not name an allocator. -/
theorem refinement_by_triples (u e : Var → Expr Loc) :
    Refines (fromInput u) (fromInput e) ↔
      ∀ φ : Value Loc → HProp Loc,
        Triple (Atom φ) (fromInput fun x => choose unit (e x)) (fun _ => True) →
        Triple (Atom φ) (fromInput fun x =>
          choose (pair (bool false) (u x)) (choose unit (pair (bool true) (e x)))) sameReplies := by
  rw [← all_entries_test]
  simp only [compare_program,fromInput_choose]
  constructor
  · intro t φ safe
    exact t.strengthen (triple_iff_wp.mp safe)
  · intro t
    exact Triple.on_groups.mpr (fun _ m => t _ m)

end
end CSL.HeapLang
