import CSL.Computation

/-! A representation theorem for transformations of the whole indexed
collection. It concerns raw semantic arrows. Program generation remains a
separate requirement. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- At each policy the action is local to that component, preserves
arbitrary unions (including the empty one), and passes an incoming
isolated fault through unchanged. These conditions characterize exactly
the Kleisli extensions. -/
theorem extend_iff (T : Collect Loc → Collect Loc) :
    (∃ k : Comp Loc, T = extend k) ↔
      (∀ (X Y : Collect Loc) a, X a = Y a → T X a = T Y a) ∧
      (∀ (I : Type) (X : I → Collect Loc) a z,
        T (fun b v => ∃ i, X i b v) a z ↔ ∃ i, T (X i) a z) ∧
      T (fun _ z => z = none) = (fun _ z => z = none) := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro X Y a e
      rw [extend_apply,extend_apply,e]
    · intro I X a z
      simp only [extend_apply,Outcome.bind_mem]
      constructor
      · rintro (⟨e,i,h⟩|⟨x,⟨i,h⟩,u⟩)
        · exact ⟨i,.inl ⟨e,h⟩⟩
        · exact ⟨i,.inr ⟨x,h,u⟩⟩
      · rintro ⟨i,⟨e,h⟩|⟨x,h,u⟩⟩
        · exact .inl ⟨e,i,h⟩
        · exact .inr ⟨x,⟨i,h⟩,u⟩
    · funext a z; apply propext
      change (z = none ∧ (none : Option (Row Loc)) = none) ∨
        (∃ x, some x = none ∧ k x a z) ↔ z = none
      simp
  · rintro ⟨component,union,failed⟩
    refine ⟨fun x => T (pure x),?_⟩
    funext X a z
    let I := {u // X a u}
    let singleton (i : I) : Collect Loc := fun _ v => v = i.val
    have e : X a = (fun v => ∃ i, singleton i a v) := by
      funext v; apply propext
      exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
    rw [component X (fun b v => ∃ i, singleton i b v) a e]
    apply propext
    rw [union,extend_apply,Outcome.bind_mem]
    constructor
    · rintro ⟨⟨u,h⟩,t⟩
      cases u with
      | none =>
        change T (fun _ v => v = none) a z at t
        rw [failed] at t
        exact .inl ⟨t,h⟩
      | some x => exact .inr ⟨x,h,t⟩
    · rintro (⟨e,h⟩|⟨x,h,t⟩)
      · refine ⟨⟨none,h⟩,?_⟩
        change T (fun _ v => v = none) a z
        rw [failed]; exact e
      · exact ⟨⟨some x,h⟩,t⟩

/-- There is no need to postulate how a lifted action computes on
other inputs once its behavior on return is fixed. -/
theorem extend_injective {c k : Comp Loc} (e : extend c = extend k) : c = k := by
  funext x
  have t := congrFun e (pure x)
  simp only [extend,pure_bind] at t
  exact t

/-- Any family of inputs, including an empty one, may be observed
by taking the union after the call. -/
theorem observe_union {I : Type} (c : Comp Loc) (U : I → Collect Loc) (z) :
    observe (extend c (fun a w => ∃ i, U i a w)) z ↔
      ∃ i, observe (extend c (U i)) z := by
  have e := ((extend_iff _).mp ⟨c,rfl⟩).2.1 I U
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨i,h⟩ := (e a z).mp m
    exact ⟨i,a,h⟩
  · rintro ⟨i,a,h⟩
    exact ⟨a,(e a z).mpr ⟨i,h⟩⟩

end
end CSL
