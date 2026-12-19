import CSL.PolicyTests
import CSL.JointTests

/-! Testing all ordinary contracts for the public unary language.
It is enough, and necessary, to replay each single source by a nonempty
family of tested policies. The same family must work for all bodies safe
on the test domain at this row. It need not work for other rows. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {D : Allocator Loc → Prop}
  {P Q : Ctx Loc} {c : Comp Loc} {x : Row Loc}

/-- The backward direction uses only the bodies under consideration.
Rows may have no exits. A tested family that places one source of a
row at a particular policy suffices to check its safety there. -/
theorem Tests.of_replay (t : Tests D P c Q)
    (replay : ∀ x a, ∃ B : Group (Allocator Loc), (∀ b, B.has b → D b) ∧
      ((∀ b, D b → ¬ c x b none) → ∀ z, c x a z ↔ ∃ b, B.has b ∧ c x b z)) :
    Triple P c Q := by
  rintro X ⟨r,h,p⟩
  let B x a := Classical.choose (replay x a)
  have support (x a b) (d : (B x a).has b) : D b :=
    (Classical.choose_spec (replay x a)).1 b d
  let Y : Collect Loc := fun b z => ∃ x a, X a (some x) ∧ (B x a).has b ∧ z = some x
  have proj : Sees Y r := by
    refine ⟨?_,?_⟩
    · rintro ⟨_,_,_,_,_,e⟩; contradiction
    intro x
    constructor
    · rintro ⟨_,w,_,m,_,e⟩; cases Option.some.inj e; exact seen h m
    · intro m
      obtain ⟨a,n⟩ := origin h m
      obtain ⟨b,d⟩ := (B x a).live
      exact ⟨b,x,a,n,d,rfl⟩
  have restricted : ∀ ⦃b z⦄, Y b z → D b := by
    rintro b _ ⟨x,a,_,g,_⟩; exact support x a b g
  have safe (v) (u : r.has v) (b) (d : D b) : ¬ c v b none := by
    let Z : Collect Loc := fun a z => Y a z ∨ (a = b ∧ z = some v)
    have good : Sees Z r := by
      refine ⟨?_,?_⟩
      · rintro ⟨a,m|⟨_,e⟩⟩
        · exact proj.safe ⟨a,m⟩
        · cases e
      intro w
      constructor
      · rintro ⟨a,m|⟨_,e⟩⟩
        · exact seen proj m
        · cases Option.some.inj e; exact u
      · intro m
        obtain ⟨a,g⟩ := origin proj m
        exact ⟨a,.inl g⟩
    have useD : ∀ ⦃a z⦄, Z a z → D a := by
      rintro a z (e|⟨rfl,_⟩)
      · exact restricted e
      · exact d
    obtain ⟨_,e,_⟩ := t Z useD ⟨r,good,p⟩
    exact step_safe e (.inr ⟨rfl,rfl⟩)
  have eq (v a) (m : X a (some v)) (z) : c v a z ↔ ∃ b, (B v a).has b ∧ c v b z :=
    (Classical.choose_spec (replay v a)).2 (safe v (seen h m)) z
  have e : observe (extend c X) = observe (extend c Y) := by
    funext z; apply propext
    constructor
    · rintro ⟨a,l⟩
      rcases (Outcome.bind_mem ..).mp l with ⟨_,m⟩|⟨v,u,k⟩
      · exact (h.safe ⟨a,m⟩).elim
      obtain ⟨b,d,w⟩ := (eq _ _ u z).mp k
      exact ⟨b,(Outcome.bind_mem ..).mpr (.inr ⟨v,⟨v,a,u,d,rfl⟩,w⟩)⟩
    · rintro ⟨b,l⟩
      rcases (Outcome.bind_mem ..).mp l with ⟨_,m⟩|⟨_,⟨v,a,u,d,e⟩,k⟩
      · exact (proj.safe ⟨b,m⟩).elim
      cases Option.some.inj e
      exact ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨_,u,(eq _ _ u z).mpr ⟨b,d,k⟩⟩)⟩
  rw [e]
  exact t Y restricted ⟨r,proj,p⟩

namespace HeapLang

private theorem source_eval {X : Collect Loc} (s : Sees X (Group.one x)) (c : Comp Loc) (z) :
    observe (extend c X) z ↔ ∃ b, X b (some x) ∧ c x b z := by
  constructor
  · rintro ⟨b,h⟩
    rcases (Outcome.bind_mem ..).mp h with ⟨_,u⟩|⟨v,l,g⟩
    · exact (s.safe ⟨b,u⟩).elim
    have e : v = x := seen s l
    subst v; exact ⟨b,l,g⟩
  · exact fun ⟨b,l,g⟩ => ⟨b,(Outcome.bind_mem ..).mpr (.inr ⟨x,l,g⟩)⟩

/-- Only singleton public entrance assertions are used for necessity.
The common matching family comes from a single joint test. -/
theorem public_policy_tests_iff :
    (∀ k : Var → Expr Loc, ∀ P Q, Tests D P (fromInput k) Q → Triple P (fromInput k) Q) ↔
    ∀ (x : Row Loc) a, ∃ B : Group (Allocator Loc), (∀ b, B.has b → D b) ∧
      ∀ k : Var → Expr Loc, (∀ b, D b → ¬ fromInput k x b none) →
        ∀ z, fromInput k x a z ↔ ∃ b, B.has b ∧ fromInput k x b z := by
  constructor
  · intro all x a
    let S (Y : Collect Loc) := (∀ ⦃b z⦄, Y b z → D b) ∧ Sees Y (Group.one x)
    have valid : saturate (fun c => ∃ k, c = fromInput k) S (fixed a (Group.one x)) := by
      rintro _ ⟨k,rfl⟩ Q h
      have tested : Tests D (AtRow x) (fromInput k) Q := by
        rintro Y d ⟨r,m,j⟩
        rw [(atRow_iff ..).mp j] at m
        exact h Y ⟨d,m⟩
      exact (all k _ _ tested) _ ⟨_,fixed_sees a _,fun _ => Iff.rfl⟩
    obtain ⟨Y,⟨d,s⟩,act⟩ := (joint_replay_iff
      (S := S) (fun _ h => ⟨_,h.2⟩)).mp valid
    refine ⟨⟨fun b => Y b (some x),origin s (x := x) rfl⟩,fun _ h => d h,?_⟩
    intro k safe z
    have ok (Z) (m : S Z) : ¬ observe (extend (fromInput k) Z) none := by
      rw [source_eval m.2]
      rintro ⟨b,n,w⟩; exact safe b (m.1 n) w
    have e := Iff.of_eq (congrFun (act k ok) z)
    rw [source_eval s,observe_fixed_one] at e
    exact e.symm
  · intro replay k P Q t
    apply t.of_replay
    intro x a
    obtain ⟨B,d,m⟩ := replay x a
    exact ⟨B,d,m k⟩

end HeapLang
end
end CSL
