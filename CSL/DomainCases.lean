import CSL.BoundsBind
import CSL.PolicyPairs

/-! Raw completions versus public programs. The prefix compares a
saved bit with a fresh pointer-reuse experiment. The check at the
end accepts a mismatch and rejects a match. -/
namespace CSL.Requery
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

/-- Each input separately permits a raw completion of the check
with a safe composite. There is no common one. No generated
completion can hide the fault even for just one of the inputs. -/
theorem common_completion :
    let g : Comp Loc := fromInput (fun x => [heap| if: x then {fault} else #()])
    Prog g ∧
    (∀ i, ∃ v, Refines v g ∧ Refines g v ∧ ∀ a,
      ¬ (compareAgain ;; v) (flagRow i) a none) ∧
    (¬ ∃ v, Refines v g ∧ Refines g v ∧ ∀ x, bothFlags.has x → ∀ a,
      ¬ (compareAgain ;; v) x a none) ∧
    ∀ i v, Prog v → Refines g v → ¬ ∀ a, ¬ (compareAgain ;; v) (flagRow i) a none := by
  intro g
  have reject (a) : g (flagRow true) a none := by
    change (Raw.ifThenElse (Raw.val (.bool true)) Raw.fault (Raw.val .unit)).run
      (flagRow true) a none
    rw [Raw.if_bool]; rfl
  have pass (a) : ¬ g (flagRow false) a none := by
    change ¬ (Raw.ifThenElse (Raw.val (.bool false)) Raw.fault (Raw.val .unit)).run
      (flagRow false) a none
    rw [Raw.if_bool]; intro h; cases h
  refine ⟨fromInput_prog _,?_,?_,?_⟩
  · intro i
    apply possible_at_row.mpr
    constructor
    · intro a bad; obtain ⟨_,_,e⟩ := (compare_eval ..).mp bad; cases e
    · intro y h
      have e := Option.some.inj ((no_match ..).mp (h (opposite i)))
      rw [e]; exact pass
  · intro src
    have forced := ((possible_safe_iff _).mp src).2 (flagRow true)
    exact forced (fun a => (fixed_exit (uniform_exact a) _).mp ⟨true,rfl⟩) .allFree (reject _)
  · intro i v p t ok
    have b := bound_at_row.mp ((compare_prog.safe_bind_iff p).mp ok)
    have reached : compareAgain (Loc := Loc) (flagRow i) .allFree (some (flagRow true)) := by
      apply (compare_eval ..).mpr
      exact ⟨i,reuse_all ..,by simp [flagRow]⟩
    have safe := b.2 _ _ reached
    have bad := reject .allFree
    rw [t _ safe] at bad
    exact safe _ bad

/-- A semantic suffix offers an extra value exactly when the first
step could not have reached its input at the current policy. It is
safe everywhere, so substitution on safe rows still works. Erasing
policy incidence between the calls incorrectly adds the extra value.
The suffix inspects a semantic computation and is outside Prog. -/
theorem separation_of_bounds :
    let f : Comp Loc := compareAgain
    ∃ g, (∀ y a, ¬ g y a none) ∧
      (∀ u v, Refines u f → Refines v g → Refines (u ;; v) (f ;; g)) ∧
      ¬ (∀ P W, BoundedBy P (f ;; g) W ↔ BoundedBy P f
        (fun w h => BoundedBy (AtRow (w,h)) g W)) := by
  intro f
  let x : Row Loc := flagRow true
  let g : Comp Loc := fun y a z => z = some (.unit,y.2) ∨
    (¬ f x a (some y) ∧ z = some (.bool true,y.2))
  have ok (y a) : ¬ g y a none := by rintro (e|⟨_,e⟩) <;> cases e
  refine ⟨g,ok,?_,?_⟩
  · apply refinement_bind_iff.mpr
    intro r h
    exact bound_at_row.mpr ⟨fun a e => h a (seq_fault.mpr (.inl e)),fun _ y _ => ok y⟩
  · intro law
    have safe (a) : ¬ (f ;; g) x a none := by
      rw [seq_fault]
      rintro (h|⟨y,_,h⟩)
      · obtain ⟨_,_,e⟩ := (compare_eval ..).mp h; cases e
      · exact ok _ _ h
    have h : f x .allFree (some x) :=
      (compare_eval ..).mpr ⟨true,reuse_all ..,by simp [x,flagRow]⟩
    have absent : ¬ f x (opposite true) (some x) := by
      intro p
      have eq := (no_match ..).mp p
      simp [x,flagRow] at eq
    obtain ⟨a,t⟩ := bound_bind_iff.mp law x safe _ _ h (opposite true) (some x)
      (.inr ⟨absent,rfl⟩)
    obtain ⟨y,m,n⟩ := seq_normal.mp t
    rcases n with e|⟨bad,_⟩
    · simp [x,flagRow] at e
    · exact bad m

end
end CSL.Requery
