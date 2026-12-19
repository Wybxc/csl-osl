import CSL.SameInput
import CSL.JointTests

/-! Comparing a single entrance with library replacement.
Both continuations and competing branches are public code. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : Ctx Loc}

/-- One comparison is universal for replacing the first arm. The second
arm in this comparison is public and fixed before choosing a candidate.
It runs the reference on the original input. -/
theorem branch_test {e : Var → Expr Loc}
    (ok : Triple P (fromInput e) (fun _ => True)) :
    ∃ b h : Var → Expr Loc,
      Triple P (either (fromInput e ;; fromInput b) (fromInput h)) sameReplies ∧
      ∀ g : Comp Loc,
        Triple P (either (g ;; fromInput b) (fromInput h)) sameReplies ↔
        ∀ k : Var → Expr Loc,
          (∀ X, Sat (observe X) P → ¬ observe (extend (fromInput e ;; fromInput k) X) none) →
          ∀ X, Sat (observe X) P →
            observe (extend (g ;; fromInput k) X) =
              observe (extend (fromInput e ;; fromInput k) X) := by
  let S := fun Y => ∃ X, Sat (observe X) P ∧ extend (fromInput e) X = Y
  have legal : ∀ Y, S Y → ∃ r, Sees Y r := by
    rintro _ ⟨X,p,rfl⟩
    obtain ⟨r,h,_⟩ := ok X p
    exact ⟨r,h⟩
  obtain ⟨u,valid,detect⟩ := one_survey legal
  let b := fun x => pair (bool false) (u x)
  let h := fun x => choose unit (pair (bool true) (invoke u (e x)))
  have live : Triple P (fromInput e ;; fromInput u) (fun _ => True) := by
    intro X p; rw [extend_seq]
    exact valid _ ⟨X,p,rfl⟩
  have read (g : Comp Loc) :
      Triple P (either (g ;; fromInput b) (fromInput h)) sameReplies ↔
        ∀ X, Sat (observe X) P → observe (extend (g ;; fromInput u) X) =
          observe (extend (fromInput e ;; fromInput u) X) := by
    apply compare_branch
    intro X p
    obtain ⟨_,a,_⟩ := live X p
    exact a.safe
  have baseline := (read (fromInput e)).mpr (fun _ _ => rfl)
  refine ⟨b,h,baseline,?_⟩
  intro g
  refine ⟨?_,fun a => replace_branch a baseline⟩
  intro t k safe X p
  have matchU := (read g).mp t X p
  rw [extend_seq,extend_seq] at matchU ⊢
  symm
  apply detect _ ⟨X,p,rfl⟩ _ matchU.symm k
  rintro _ ⟨Y,q,rfl⟩
  rw [← extend_seq]
  exact safe Y q

open Requery Classical

/-- The exact two-row entrance is invariant under negation. Even
arbitrary semantic suffixes have the same contracts. But one copy of
the old client in another arm distinguishes the swap. -/
theorem flags_in_choice :
    let P := Atom (Function.curry (bothFlags (Loc := Loc)).has)
    let swap := fun x => [heap| x = #false]
    (∀ (k : Comp Loc) Q,
      Triple P (fromInput var ;; k) Q ↔ Triple P (fromInput swap ;; k) Q) ∧
    ¬ (∀ (k h : Var → Expr Loc) Q,
      Triple P (either (fromInput var ;; fromInput k) (fromInput h)) Q →
      Triple P (either (fromInput swap ;; fromInput k) (fromInput h)) Q) := by
  intro P swap
  have left (k : Comp Loc) : (fromInput var ;; k) = k := by
    funext x; change (pure x >>= k) = k x; rw [pure_bind]
  have flip (u : Bool) : fromInput swap (flagRow (Loc := Loc) u) = pure (flagRow (!u)) := by
    change (Raw.equal (Raw.val (.bool u)) (Raw.val (.bool false))).run (flagRow u) = _
    rw [Raw.equal,Raw.binary_val,bool_eq]
    cases u <;> rfl
  have perm : Triple P (fromInput swap) P := permute_flags false
  constructor
  · intro k Q
    rw [left]
    refine ⟨fun m => perm.bind m,?_⟩
    intro t
    apply (perm.bind t).congr
    intro r u x m
    rw [show r = bothFlags from atom_has.mp u] at m
    obtain ⟨a,rfl⟩ := m
    rw [seq,flip,show ∀ w : Row Loc, extend (fromInput swap ;; k) (pure w) =
      (fromInput swap ;; k) w from fun w => pure_bind w _]
    rw [seq,flip,Bool.not_not]
    exact pure_bind _ _
  · intro sub
    have safe (X) (m : Sat (observe X) P) :
        ¬ observe (extend (fromInput var ;; compareAgain) X) none := by
      rw [left]
      refine safe_extend m.choose_spec.1 ?_
      intro a x _ bad
      obtain ⟨_,_,e⟩ := (compare_eval ..).mp bad
      cases e
    have eq := choice_iff_same_input.mp sub (fun x => [heap| {probe} = x]) safe
      mismatched ⟨_,same_visible_input,both_real⟩
    change observe (extend (fromInput swap ;; compareAgain) mismatched) =
      observe (extend (fromInput var ;; compareAgain) mismatched) at eq
    rw [left] at eq
    have hit : observe (extend (fromInput swap ;; compareAgain) (mismatched (Loc := Loc)))
        (some (flagRow true)) := by
      refine ⟨opposite true,step.mpr ⟨flagRow true,⟨true,rfl,rfl⟩,?_⟩⟩
      rw [seq,flip]
      change (pure _ >>= compareAgain) _ _
      rw [pure_bind,compare_eval]
      exact ⟨false,(Classical.choose_spec (realize Heap.emp (!true)) false).mpr rfl,by simp [flagRow]⟩
    rw [eq] at hit
    have bad : flagRow (Loc := Loc) true = flagRow false :=
      (mismatched_exact.mem _).mp hit
    simp [flagRow] at bad

/-- Using the most permissive policy for normal results is too
coarse, even together with every standalone contract. -/
theorem maximal_policy_insufficient :
    (∀ x, query (Loc := Loc) false x .allFree = query true x .allFree) ∧
    (∀ P Q : Ctx Loc, Triple P (query false) Q ↔ Triple P (query true) Q) ∧
    ¬ Refines (query (Loc := Loc) true) (query false) := by
  refine ⟨?_,fun P Q => same_theory P Q _ _,?_⟩
  · intro x; funext z; apply propext
    rw [query_eval,query_eval]
    constructor
    · rintro ⟨b,_,e⟩; exact ⟨!b,reuse_all ..,by simpa using e⟩
    · rintro ⟨b,_,e⟩; exact ⟨!b,reuse_all ..,e⟩
  · intro h
    let x : Row Loc := (.unit,.emp)
    exact switched_fails x ((h.seq (.refl _) (query_prog _) compare_prog).triple (client x))


/-- A check that always forwards normal requests. For a missing
request the old implementation demands reuse of a released address. -/
def requireReuse (b : Bool) (x : Var) : Expr Loc :=
  [heap| if: x = #() then (if: {probe} then {bool b} else {fault}) else x]

private theorem regular (b : Bool) (x : Row Loc) (h : x.1 ≠ .unit) :
    fromInput (requireReuse b) x = pure x := by
  simp only [fromInput,input,requireReuse,ifThenElse,equal,var,unit,Raw.equal,
    Raw.binary_val,Raw.if_bool,decide_eq_false h,Bool.false_eq_true,ite_false]
  rfl

private theorem missing (b : Bool) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (requireReuse b) (.unit,h) a z ↔
      (reuse a h false ∧ z = none) ∨
      (reuse a h true ∧ z = some (.bool b,h)) := by
  simp only [fromInput,input,requireReuse,ifThenElse,equal,var,unit,Raw.equal,
    Raw.binary_val,Raw.if_bool,decide_true,ite_true]
  let k := branch Raw.isTrue (constVal (Value.bool (Loc := Loc) b)) (Raw.onFalse Raw.fault.run)
  change (probe.run ;; k) (.unit,h) a z ↔ _
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,bad⟩|⟨y,u,m⟩)
    · obtain ⟨_,_,d⟩ := (probe_eval ..).mp bad
      cases d
    · obtain ⟨d,w,e⟩ := (probe_eval ..).mp u
      cases Option.some.inj e
      cases d
      · exact .inl ⟨w,m⟩
      · exact .inr ⟨w,m⟩
  · rintro (⟨p,e⟩|⟨p,e⟩)
    · exact .inr ⟨_,(probe_eval ..).mpr ⟨false,p,rfl⟩,e⟩
    · exact .inr ⟨_,(probe_eval ..).mpr ⟨true,p,rfl⟩,e⟩

/-- The two implementations agree for every regular request and refine
one another. On the missing request they disagree even at a particular
policy where both are safe. Another policy can cause a fault there. -/
theorem unsafe_row_erased (h : Heap Loc) :
    (∀ b x, (x : Row Loc).1 ≠ .unit → fromInput (requireReuse b) x = pure x) ∧
    (∀ b d, Refines (fromInput (requireReuse (Loc := Loc) b)) (fromInput (requireReuse d))) ∧
    (∃ a, ∀ b z, fromInput (requireReuse b) (.unit,h) a z ↔ z = some (.bool b,h)) ∧
    (∃ a, ∀ b z, fromInput (requireReuse b) (.unit,h) a z ↔ z = none) := by
  refine ⟨regular,?_,?_,?_⟩
  · rintro b d ⟨v,u⟩ ok
    by_cases e : v = .unit
    · subst v
      exact False.elim (ok _ ((missing ..).mpr (.inl ⟨reuse_all ..,rfl⟩)))
    · rw [regular b _ e,regular d _ e]
  · obtain ⟨a,p⟩ := realize h true
    exact ⟨a,fun b z => by rw [missing]; simp [p]⟩
  · obtain ⟨a,p⟩ := realize h false
    exact ⟨a,fun b z => by rw [missing]; simp [p]⟩


/-- Keeping the outer argument through a lexical let requires only
an explicit pair. Both implementations use the same re-bound body. -/
theorem lexical_refinement {u e : Var → Expr Loc}
    (t : Refines (fromInput u) (fromInput e)) (k : Var → Var → Expr Loc) :
    Refines (fromInput fun x => letIn (u x) (k x))
      (fromInput fun x => letIn (e x) (k x)) := by
  obtain ⟨_,factor,_⟩ := let_pair k
  rw [factor,factor]
  apply Refines.seq _ (.refl _) (fromInput_prog _) (fromInput_prog _)
  rw [fromInput_pair,fromInput_pair]
  exact .input (fun v => t.seq (.refl _) (fromInput_prog _) (.ret _))

end
end CSL.HeapLang
