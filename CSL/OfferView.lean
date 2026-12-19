import CSL.Offers
import CSL.Future

/-! An execution boundary can record finite sets of simultaneous
positive answers separately for each current row. This is an internal
representation of the information needed by continuations. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {X Y : Collect Loc}

def possibleOffers (X : Collect Loc) (x : Row Loc) (t : List (Heap Loc × Loc)) : Prop :=
  ∃ a, X a (some x) ∧ a.supplies t

theorem possibleOffers_empty (X : Collect Loc) (x : Row Loc) :
    possibleOffers X x [] ↔ observe X (some x) := by
  simp [possibleOffers,Allocator.supplies,observe]

/-- An exit needs evidence u. To answer a subsequent query t at that
exit we must ask for both from one source, even when they overlap. -/
theorem FiniteEvidence.extend_offers (d : FiniteEvidence c) (X : Collect Loc)
    (y : Row Loc) (t : List (Heap Loc × Loc)) :
    possibleOffers (extend c X) y t ↔ ∃ x u, possibleOffers X x (t ++ u) ∧
      ∀ b, b.supplies u → c x b (some y) := by
  constructor
  · rintro ⟨a,m,p⟩
    obtain ⟨x,o,l⟩ := step.mp m
    obtain ⟨u,g,k⟩ := d l
    exact ⟨x,u,⟨a,o,fun w e => (List.mem_append.mp e).elim (p w) (g w)⟩,k⟩
  · rintro ⟨x,u,⟨a,o,e⟩,k⟩
    exact ⟨a,step.mpr ⟨x,o,k a (fun w i => e w (List.mem_append_right _ i))⟩,
      fun w i => e w (List.mem_append_left _ i)⟩

theorem FiniteEvidence.observe_extend (d : FiniteEvidence c) (X : Collect Loc)
    (z : Option (Row Loc)) :
    observe (extend c X) z ↔ (z = none ∧ observe X none) ∨
      ∃ x u, possibleOffers X x u ∧ ∀ b, b.supplies u → c x b z := by
  constructor
  · rintro ⟨a,m⟩
    rcases (Outcome.bind_mem ..).mp m with ⟨rfl,bad⟩|⟨x,o,l⟩
    · exact .inl ⟨rfl,a,bad⟩
    obtain ⟨u,g,k⟩ := d l
    exact .inr ⟨x,u,⟨a,o,g⟩,k⟩
  · rintro (⟨rfl,a,h⟩|⟨x,u,⟨a,o,e⟩,k⟩)
    · exact ⟨a,(Outcome.bind_mem ..).mpr (.inl ⟨rfl,h⟩)⟩
    · exact ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨x,o,k a e⟩)⟩

private theorem observe_id (X : Collect Loc) : extend (CSL.ret id) X = X := by
  change (X >>= pure) = X
  rw [bind_pure]

/-- Semantic observers can ask about any table, including ones that a
program starting on x cannot reach. -/
private theorem query (x : Row Loc) (t : List (Heap Loc × Loc)) :
    ∃ k : Comp Loc, FiniteEvidence k ∧ ∀ X,
      (observe (extend k X) (some x) ↔ possibleOffers X x t) ∧
      (observe (extend k X) none ↔ observe X none) := by
  let k : Comp Loc := fun w a z => w = x ∧ a.supplies t ∧ z = some x
  refine ⟨k,fun _ _ _ h => ⟨t,h.2.1,fun _ m => ⟨h.1,m,h.2.2⟩⟩,?_⟩
  intro X
  constructor
  · constructor
    · rintro ⟨a,o⟩
      obtain ⟨w,m,rfl,p,_⟩ := step.mp o
      exact ⟨a,m,p⟩
    · rintro ⟨a,m,p⟩
      exact ⟨a,step.mpr ⟨x,m,rfl,p,rfl⟩⟩
  · constructor
    · rintro ⟨a,o⟩
      rcases (Outcome.fault ..).mp o with m|⟨_,_,_,_,e⟩
      · exact ⟨a,m⟩
      · cases e
    · exact fun ⟨a,m⟩ => ⟨a,(Outcome.fault ..).mpr (.inl m)⟩

/-- Coarsest information for the entire Outcome, including normal exits
that coexist with a fault. Necessity quantifies over all computations
with finite evidence. Sufficiency thus also covers generated programs. -/
theorem offer_observations_iff :
    (∀ k, FiniteEvidence k → observe (extend k X) = observe (extend k Y)) ↔
      (observe X none ↔ observe Y none) ∧ possibleOffers X = possibleOffers Y := by
  constructor
  · intro h
    have idEq := h _ (Prog.ret id).finite_evidence
    rw [observe_id,observe_id] at idEq
    refine ⟨by rw [idEq],?_⟩
    funext x t; apply propext
    obtain ⟨k,d,r⟩ := query x t
    rw [← (r X).1,← (r Y).1,h k d]
  · rintro ⟨bad,p⟩ k d
    funext z; apply propext
    rw [d.observe_extend,d.observe_extend,bad,p]

/-- For ordinary assertion observations with a successful alternative,
once a fault is present the remaining tables can all be forgotten. -/
theorem future_finite_iff :
    future FiniteEvidence X = future FiniteEvidence Y ↔
      (observe X none ↔ observe Y none) ∧ (¬ observe X none → possibleOffers X = possibleOffers Y) := by
  constructor
  · intro h
    have q (k) (d : FiniteEvidence k) (z) :
        (observe (extend k X) none ∨ observe (extend k X) z) ↔
        (observe (extend k Y) none ∨ observe (extend k Y) z) :=
      Iff.of_eq (congrFun (congrFun h ⟨k,d⟩) z)
    have bad := q _ (Prog.ret id).finite_evidence none
    simp only [observe_id,or_self] at bad
    refine ⟨bad,?_⟩
    intro ok
    funext x t; apply propext
    obtain ⟨k,d,r⟩ := query x t
    simpa only [(r X).1,(r Y).1,(r X).2,(r Y).2,← bad,ok,false_or] using q k d (some x)
  · rintro ⟨bad,p⟩
    funext k z; apply propext
    unfold future
    by_cases h : observe X none
    · have fail (U : Collect Loc) (b : observe U none) : observe (extend k.val U) none :=
        (k.property.observe_extend U none).mpr (.inl ⟨rfl,b⟩)
      simp [fail X h,fail Y (bad.mp h)]
    · rw [offer_observations_iff.mpr ⟨bad,p h⟩ _ k.property]

end
end CSL
