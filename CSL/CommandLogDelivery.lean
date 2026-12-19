import CSL.CommandLogAlternatives
import CSL.CommandAuditRouter

/-! The stronger retry information is obtained from the same
reviewer contract, including for the deployed two-provider test. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {n : Nat}
  {P Q : HCtx Loc} {c : Cmd Loc}

theorem managed_outcomes (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    Triple (Resource (pt (.loc d) old) P)
      (managedLog (.loc q) (.loc r) (.loc d) c)
      (Resource (pt (.loc d) .unit) (retryOutcomes (.loc q))) := by
  unfold managedLog
  apply (open_status d old _).bind
  apply Triple.bind _ (close_frame _ .unit _)
  exact (frame check made _).bind (log_via_slot d (merge_retry _) (log_outcomes q r))

theorem keep_outcomes (d : Loc) (b : Bool)
    (shape : Q ⊢ᶜ Upper (Atom (releasable (.loc q) (.loc r))))
    (flag : Q ⊢ᶜ Upper (Atom (fun h => h.get q = some (.bool b)))) :
    Triple (Resource (statusSlot d) Q) (keepDecision (.loc q) (.loc r) (.loc d))
      (Resource (pt (.loc d) (.bool b)) (retryOutcomes (.loc q))) :=
  keep_after d b flag
    ((log_via_slot d (merge_retry _) (log_outcomes q r)).strengthen (resource_mono shape))

/-- Even if only a subset of the input requests makes progress,
each failure brings a success and a non-attempt of that decision. -/
theorem audited_outcomes (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c
      (Plus (Upper (Atom (fun h => ∃ w,
        hsep (pt (.loc q) (.bool true)) (pt (.loc r) w) h)))
        (Upper (Atom (pt (.loc q) (.bool false)))))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let out := fun b => Resource (pt z (.bool b)) (retryOutcomes x)
    Triple (Resource (pt z old) P) (auditedLog x y z c) (Plus (out true) (out false)) := by
  intro x y z out
  apply (open_status d old _).bind
  apply (frame check made (statusSlot d)).bind
  rw [resource_plus]
  apply Triple.plus
  · apply keep_outcomes
    · exact fun _ m => upper_atom.mpr fun _ i => .inr (upper_atom.mp m i)
    · intro s m
      apply upper_atom.mpr
      intro h i
      obtain ⟨_,w⟩ := upper_atom.mp m i
      exact load_cell w
  · apply keep_outcomes
    · exact fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i)
    · exact fun _ m => upper_atom.mpr fun _ i => load_one (upper_atom.mp m i)

/-- Strengthening all four classes changes no obligation at
either library boundary. This compares the two tests of the actual
customer, not arbitrary code claiming to implement the logger. -/
theorem router_outcomes_iff {lib : Bool → (Fin n → Loc) → Cmd Loc}
    (qr : q ≠ r) (src : ∀ m, Source (lib m)) (ι : Bool → Fin n → Loc)
    (room : ∀ m, P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι m i ∈ xs) ∧ d ∉ xs ∧ within xs h))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let service := fun m => auditedLog x y z (lib m (ι m))
    let out := fun m b => Resource (pt z (.pair (.bool m) (.bool b))) (retryOutcomes x)
    Triple (Sep P (Atom (fun f => ∃ m, pt z (.bool m) f))) (reportBy z service)
      (SumOf fun m => Plus (out m true) (out m false)) ↔
      ∀ m, Triple P (lib m (ι m))
        (Plus (Upper (Atom (fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h)))
          (Upper (Atom (pt x (.bool false))))) := by
  intro x y z service out
  refine (reportBy_iff service d P (fun _ _ => retryOutcomes x)).trans ?_
  apply forall_congr'
  intro m
  constructor
  · intro t
    apply (audited_iff qr (src m) (ι m) (room m) (.bool m)).mp
    apply t.weaken
    intro s u
    obtain ⟨l,f,rfl,v,w⟩ := plus_iff.mp u
    have bound : retryOutcomes x ⊢ᶜ recorded x := fun _ j => (retryOutcomes_iff.mp j).1
    exact plus_iff.mpr ⟨l,f,rfl,resource_mono bound v,resource_mono bound w⟩
  exact audited_outcomes d _ ((src m).program (ι m))

end
end CSL.Cmd.Settlement
