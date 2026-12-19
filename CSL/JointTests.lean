import CSL.Survey
import CSL.Experiments
import CSL.Result

/-! Simultaneous agreement for the public unary language. The one
experiment used below may be an infinite choice, selected using the
reference entrance. It need not be computable. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {S : Collect Loc → Prop} {X Y : Collect Loc}

theorem lift_basis {f : Comp Loc} {u : Nat → Var → Expr Loc}
    (basis : ∀ x a z, f x a z ↔
      ∃ i, Below (fromInput (u i)) f ∧ fromInput (u i) x a z)
    (X : Collect Loc) (ok : ¬ observe X none) (z) :
    observe (extend f X) z ↔
      ∃ i, Below (fromInput (u i)) f ∧ observe (extend (fromInput (u i)) X) z := by
  simp only [observe,extend_apply,Outcome.bind_mem]
  constructor
  · rintro ⟨a,⟨_,bad⟩|⟨x,h,m⟩⟩
    · exact False.elim (ok ⟨a,bad⟩)
    obtain ⟨i,le,b⟩ := (basis x a z).mp m
    exact ⟨i,le,a,.inr ⟨x,h,b⟩⟩
  · rintro ⟨i,le,a,t|⟨x,h,b⟩⟩
    · exact ⟨a,.inl t⟩
    · exact ⟨a,.inr ⟨x,h,le x a z b⟩⟩

/-- For a fixed set of legal indexed executions, one ordinary unary
client is valid on the entire set and detects all differences visible
to any client safe on that set, including clients that can be silent. -/
theorem one_survey (legal : ∀ X, S X → ∃ r, Sees X r) :
    ∃ b : Var → Expr Loc,
      (∀ X, S X → Sat (observe (extend (fromInput b) X)) (fun _ => True)) ∧
      ∀ X, S X → ∀ Y, observe (extend (fromInput b) X) = observe (extend (fromInput b) Y) →
        ∀ k : Var → Expr Loc, (∀ Z, S Z → ¬ observe (extend (fromInput k) Z) none) →
          observe (extend (fromInput k) X) = observe (extend (fromInput k) Y) := by
  obtain ⟨u,basis⟩ := unary_basis Loc
  let I := {i : Nat // ∀ Z, S Z → ¬ observe (extend (fromInput (u i)) Z) none}
  let number : I → Nat := Subtype.val
  let tests (i : I) := u i.val
  have inj : ∀ i j, number i = number j → i = j := fun _ _ h => Subtype.ext h
  have valid := survey_valid legal number tests (fun i => i.property)
  refine ⟨survey number tests,valid,?_⟩
  intro X p Y e k safe
  obtain ⟨_,hx,_⟩ := valid X p
  have okX : ¬ observe X none := fun h => hx.safe ((survey_fault ..).mpr (.inl h))
  have okY : ¬ observe Y none := by
    intro h; apply hx.safe; rw [e]
    exact (survey_fault ..).mpr (.inl h)
  funext z; apply propext
  rw [lift_basis (basis k) X okX, lift_basis (basis k) Y okY]
  apply exists_congr
  intro i
  apply and_congr_right
  intro le
  have select (Z) (m : S Z) : ¬ observe (extend (fromInput (u i)) Z) none := by
    obtain ⟨_,g⟩ := legal Z m
    exact fun h => safe Z m ((lift_basis (basis k) Z g.safe none).mpr ⟨i,le,h⟩)
  exact Iff.of_eq (congrFun (survey_decode inj tests hx.safe e ⟨i,select⟩) z)


/-- The same original execution works simultaneously for all safe
public unary continuations. The reference set need not be closed
under unions, and the candidates need not be individually live. -/
theorem joint_replay_iff (legal : ∀ X, S X → ∃ r, Sees X r) :
    saturate (fun c => ∃ k, c = fromInput k) S Y ↔
      ∃ X, S X ∧ ∀ k : Var → Expr Loc,
        (∀ Z, S Z → ¬ observe (extend (fromInput k) Z) none) →
        observe (extend (fromInput k) X) = observe (extend (fromInput k) Y) := by
  constructor
  · intro m
    obtain ⟨b,valid,detect⟩ := one_survey legal
    obtain ⟨X,p,e⟩ := saturate_iff.mp m (fromInput b) ⟨_,rfl⟩ valid
    exact ⟨X,p,detect X p Y e⟩
  · rintro ⟨X,p,eq⟩
    apply saturate_iff.mpr
    rintro _ ⟨k,rfl⟩ ok
    refine ⟨X,p,eq k ?_⟩
    intro Z m
    obtain ⟨_,h,_⟩ := ok Z m
    exact h.safe

/-- A single ordinary postcondition on one unary client describes
the largest set preserving all the common contracts on S. -/
theorem single_test (legal : ∀ X, S X → ∃ r, Sees X r) :
    ∃ (b : Var → Expr Loc) (R : Ctx Loc), ∀ Y,
      saturate (fun c => ∃ k, c = fromInput k) S Y ↔
        Sat (observe (extend (fromInput b) Y)) R := by
  obtain ⟨b,valid,detect⟩ := one_survey legal
  refine ⟨b,fun r => ∃ X, S X ∧ Sees (extend (fromInput b) X) r,?_⟩
  intro Y
  constructor
  · intro m
    apply m _ ⟨b,rfl⟩
    intro X p
    obtain ⟨r,h,_⟩ := valid X p
    exact ⟨r,h,X,p,h⟩
  · rintro ⟨r,h,X,p,g⟩
    apply (joint_replay_iff legal).mpr
    refine ⟨X,p,detect X p Y ?_⟩
    funext z; apply propext
    cases z with
    | none => exact iff_of_false g.safe h.safe
    | some z => exact (g.mem z).trans (h.mem z).symm


variable {P : Ctx Loc} {f : Comp Loc}

/-- The experiment and the ordinary postcondition depend on the reference
entrance and producer only. A candidate can change the entrance as well
as the implementation. It need not itself be assumed valid. -/
theorem single_client (ok : Triple P f (fun _ => True)) :
    ∃ (b : Var → Expr Loc) (R : Ctx Loc),
      Triple P (f ;; fromInput b) R ∧
      ∀ (P' : Ctx Loc) (g : Comp Loc),
        Triple P' (g ;; fromInput b) R ↔
          ∀ (k : Var → Expr Loc) Q,
            Triple P (f ;; fromInput k) Q → Triple P' (g ;; fromInput k) Q := by
  let S := fun Y => ∃ X, Sat (observe X) P ∧ extend f X = Y
  have legal : ∀ Y, S Y → ∃ r, Sees Y r := by
    rintro _ ⟨X,p,rfl⟩
    obtain ⟨r,h,_⟩ := ok X p
    exact ⟨r,h⟩
  obtain ⟨b,R,test⟩ := single_test legal
  have refTest : Triple P (f ;; fromInput b) R := by
    intro X p
    rw [extend_seq]
    exact (test _).mp (mem_saturate ⟨X,p,rfl⟩)
  refine ⟨b,R,refTest,?_⟩
  intro P' g
  refine ⟨?_,fun t => t b R refTest⟩
  intro u k Q t X p
  have h := u X p
  rw [extend_seq] at h ⊢
  apply (test _).mpr h _ ⟨k,rfl⟩
  rintro _ ⟨Z,q,rfl⟩
  rw [← extend_seq]
  exact t Z q

/-- A single public cut suffices to check completeness of ordinary cuts
at this entrance, for all postconditions and public unary clients. -/
theorem single_cut (ok : Triple P f (fun _ => True)) :
    ∃ (b : Var → Expr Loc) (R : Ctx Loc),
      Triple P (f ;; fromInput b) R ∧
      (HasCut P f (fromInput b) R ↔
        ∀ (k : Var → Expr Loc) Q,
          Triple P (f ;; fromInput k) Q → HasCut P f (fromInput k) Q) := by
  obtain ⟨b,R,t,test⟩ := single_client ok
  refine ⟨b,R,t,?_,fun h => h b R t⟩
  rintro ⟨M,first,last⟩ k Q u
  have id_l (c : Comp Loc) : (CSL.ret id ;; c) = c := by
    funext x
    change (pure x >>= c) = c x
    rw [pure_bind]
  have h := (test M (CSL.ret id)).mp (by rw [id_l]; exact last) k Q u
  rw [id_l] at h
  exact ⟨M,first,h⟩


/-- Calling a unary library on an explicit pair inside a lexical body
agrees with retaining that pair just for the call. -/
theorem let_invoke_pair (e b : Var → Expr Loc) :
    fromInput (fun x => letIn (e x) (fun y => invoke b (pair (var x) (var y)))) =
      fromInput (fun x => pair (var x) (e x)) ;; fromInput b := by
  rw [← return_pair,← fromInput_invoke]
  funext z
  simp only [fromInput,input,letIn,invoke,bindAt,Raw.let_assoc]

/-- The same result for actual lexical clients. No assumption about
the existence of public cuts for these clients is required. -/
theorem single_let {e : Var → Expr Loc} (ok : Triple P (fromInput e) (fun _ => True)) :
    ∃ (b : Var → Var → Expr Loc) (R : Ctx Loc),
      Triple P (fromInput fun x => letIn (e x) (b x)) R ∧
      ∀ (P' : Ctx Loc) (g : Var → Expr Loc),
        Triple P' (fromInput fun x => letIn (g x) (b x)) R ↔
          ∀ (k : Var → Var → Expr Loc) Q,
            Triple P (fromInput fun x => letIn (e x) (k x)) Q →
              Triple P' (fromInput fun x => letIn (g x) (k x)) Q := by
  have pair_ok : Triple P (fromInput fun x => pair (var x) (e x)) (fun _ => True) := by
    have eq := project_after_pair false e
    simp only [Bool.false_eq_true,ite_false] at eq
    rw [← eq] at ok
    exact ok.reach.weaken (fun _ _ => trivial)
  obtain ⟨b,R,t,test⟩ := single_client pair_ok
  let body := fun x y => invoke b (pair (var x) (var y))
  have valid : Triple P (fromInput fun x => letIn (e x) (body x)) R := by
    unfold body; rw [let_invoke_pair]; exact t
  refine ⟨body,R,valid,?_⟩
  intro P' g
  refine ⟨?_,fun h => h body R valid⟩
  intro u k Q v
  unfold body at u
  rw [let_invoke_pair] at u
  obtain ⟨_,factor,_⟩ := let_pair k
  rw [factor] at v ⊢
  exact (test _ _).mp u _ Q v


/-- Fixed in advance, countably many ordinary tests determine all
postcondition implications between two individual legal collections.
The tests are programs, not individual Boolean questions. -/
theorem countable_observations (Loc : Type) [InfiniteLoc Loc] :
    ∃ b : Nat → Var → Expr Loc, ∀ {X Y : Collect Loc} {r s}, Sees X r → Sees Y s →
      ((∀ i Q, Sat (observe (extend (fromInput (b i)) X)) Q →
        Sat (observe (extend (fromInput (b i)) Y)) Q) ↔
       ∀ (k : Var → Expr Loc) Q, Sat (observe (extend (fromInput k) X)) Q →
        Sat (observe (extend (fromInput k) Y)) Q) := by
  obtain ⟨u,basis⟩ := unary_basis Loc
  let tests := fun (i : Nat) (_ : Unit) => u i
  let number := fun _ : Unit => 0
  let b := fun i => survey number (tests i)
  refine ⟨b,?_⟩
  intro X Y r s hx hy
  refine ⟨?_,fun h i => h (b i)⟩
  intro h k Q p
  let S := fun Z => X = Z
  have legal : ∀ Z, S Z → ∃ r, Sees Z r := by rintro Z hZ; rw [← show X = Z from hZ]; exact ⟨r,hx⟩
  have m : saturate (fun c => ∃ i, c = fromInput (b i)) S Y := by
    rintro _ ⟨i,rfl⟩ R t; exact h i R (t X rfl)
  have same : observe (extend (fromInput k) X) = observe (extend (fromInput k) Y) := by
    funext z; apply propext
    rw [lift_basis (basis k) X hx.safe,lift_basis (basis k) Y hy.safe]
    apply exists_congr; intro i
    apply and_congr_right; intro d
    have safe : ∀ j Z, S Z → ¬ observe (extend (fromInput (tests i j)) Z) none := by
      intro _ Z hZ; rw [← show X = Z from hZ]; intro bad
      obtain ⟨_,v,_⟩ := p
      exact v.safe ((lift_basis (basis k) X hx.safe none).mpr ⟨i,d,bad⟩)
    have valid := survey_valid legal number (tests i) safe
    obtain ⟨Z,hZ,e⟩ := saturate_iff.mp m _ ⟨i,rfl⟩ valid
    rw [← show X = Z from hZ] at e
    obtain ⟨_,v,_⟩ := valid _ rfl
    exact iff_of_eq (congrFun (survey_decode (number := number)
      (fun _ _ _ => rfl) (tests i) v.safe e ()) z)
  rw [← same]; exact p

end
end CSL.HeapLang
