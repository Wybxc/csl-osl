import CSL.Cut

/-! Recovering the second premise of bind after a deterministic
partial function. A silent input needs no progress premise of its own. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {f g : Comp Loc}

/-- On each allowed starting row, a normal result if present is
unique and present under every strategy. Safety comes from the
original composite. Multiple inputs can have the same result. -/
theorem Triple.after_partial (t : Triple P (f ;; g) Q)
    (one : ∀ ⦃r⦄, P r → ∀ ⦃x⦄, r.has x → ∀ a y, f x a (some y) →
      ∀ b z, f x b (some z) ↔ z = y) :
    Triple (Reach P f) g Q := by
  rintro Y ⟨s,out,X,⟨r,hx,pre⟩,mid⟩
  let Z : Collect Loc := fun b z => ∃ x, r.has x ∧ z = some x ∧
    ∀ y, f x b (some y) → Y b (some y)
  have back : Sees Z r := by
    refine ⟨?_,?_⟩
    · rintro ⟨_,_,_,e,_⟩; contradiction
    intro x
    constructor
    · rintro ⟨_,u,m,e,_⟩
      cases Option.some.inj e; exact m
    · intro m
      obtain ⟨a,v⟩ := origin hx m
      by_cases hit : ∃ y, f x a (some y)
      · obtain ⟨y,k⟩ := hit
        obtain ⟨b,u⟩ := origin out ((exit_iff mid y).mpr ⟨a,x,v,k⟩)
        refine ⟨b,x,m,rfl,fun z e => ?_⟩
        rw [(one pre m a y k b z).mp e]; exact u
      · exact ⟨a,x,m,rfl,fun y k => (hit ⟨y,k⟩).elim⟩
  obtain ⟨_,ok,_⟩ := t.reach.run back pre
  have eq : extend f Z = Y := by
    funext b z; apply propext
    cases z with
    | none => exact iff_of_false (fun bad => ok.safe ⟨b,bad⟩) (fun bad => out.safe ⟨b,bad⟩)
    | some y =>
      rw [step]
      constructor
      · rintro ⟨x,⟨u,_,e,m⟩,k⟩
        cases Option.some.inj e; exact m y k
      · intro hit
        obtain ⟨a,x,v,k⟩ := (exit_iff mid y).mp (seen out hit)
        have m := seen hx v
        refine ⟨x,⟨x,m,rfl,fun z u => ?_⟩,(one pre m a y k b y).mpr rfl⟩
        rw [(one pre m a y k b z).mp u]; exact hit
  have final := t Z ⟨r,back,pre⟩
  rw [extend_seq,eq] at final
  exact final

end
end CSL
