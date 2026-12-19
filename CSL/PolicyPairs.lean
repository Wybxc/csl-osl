import CSL.Requery
import CSL.Coverage
import CSL.Branch

/-! A single policy shared by the group gives a false positive, even
with two safe inputs and no divergence. The input test and proof use
the actual re-query program, not an unconstrained semantic function. -/
namespace CSL.Requery
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

def flagRow (b : Bool) : Row Loc := (Value.bool b,Heap.emp)
def bothFlags : Cap Loc := ⟨fun x => ∃ b, x = flagRow b,_,true,rfl⟩

theorem both_real : Atom (Function.curry bothFlags.has) (bothFlags (Loc := Loc)) := fun _ => Iff.rfl

/-- At each fixed policy the two input bits together produce both answers.
The matching input may depend on which identities may be reused. -/
theorem uniform_exact (a : Allocator Loc) :
    Sees (extend compareAgain (fixed a bothFlags)) bothFlags := by
  apply sees_extend (fixed_sees a bothFlags)
  · intro b x _ bad
    obtain ⟨_,_,e⟩ := (compare_eval ..).mp bad; contradiction
  · intro y; constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨p,hp⟩ := reuse_live a (Heap.emp : Heap Loc)
      let u := if v then p else !p
      refine ⟨a,flagRow u,⟨rfl,_,⟨u,rfl⟩,rfl⟩,(compare_eval ..).mpr ⟨p,hp,?_⟩⟩
      dsimp only [flagRow]
      have e : decide (Value.bool (Loc := Loc) p = .bool u) = v := by
        apply Bool.eq_iff_iff.mpr; unfold u; cases v <;> cases p <;> simp
      exact congrArg (fun b => some (Value.bool b, Heap.emp)) e.symm
    · rintro ⟨b,x,⟨_,z,⟨i,rfl⟩,e⟩,t⟩
      cases Option.some.inj e
      obtain ⟨p,_,g⟩ := (compare_eval ..).mp t
      exact ⟨_,Option.some.inj g⟩

def opposite (v : Bool) : Allocator Loc :=
  Classical.choose (realize Heap.emp (!v))

theorem no_match (v : Bool) (z) :
    compareAgain (flagRow v) (opposite (Loc := Loc) v) z ↔ z = some (flagRow false) := by
  rw [compare_eval]
  have e (d) : reuse (opposite (Loc := Loc) v) Heap.emp d ↔ d = !v :=
    Classical.choose_spec (realize Heap.emp (!v)) d
  unfold flagRow
  simp only [e,exists_eq_left,bool_eq]
  cases v <;> rfl

/-- Pair each input with an individually legal policy that always misses. -/
def mismatched : Collect Loc := fun a z => ∃ v, a = opposite v ∧ z = some (flagRow v)

theorem same_visible_input : Sees (mismatched (Loc := Loc)) bothFlags := by
  constructor
  · rintro ⟨_,_,_,bad⟩; contradiction
  · intro x; constructor
    · rintro ⟨_,v,_,g⟩; exact ⟨v,Option.some.inj g⟩
    · rintro ⟨v,rfl⟩; exact ⟨_,v,rfl,rfl⟩

theorem mismatched_exact :
    Sees (extend compareAgain (mismatched (Loc := Loc))) (Group.one (flagRow (Loc := Loc) false)) := by
  apply sees_extend same_visible_input
  · rintro _ x ⟨v,rfl,e⟩ h
    cases Option.some.inj e
    cases (no_match v none).mp h
  · intro y; constructor
    · rintro rfl
      exact ⟨_,_,⟨true,rfl,rfl⟩,(no_match ..).mpr rfl⟩
    · rintro ⟨_,x,⟨v,rfl,e⟩,h⟩
      cases Option.some.inj e
      exact Option.some.inj ((no_match ..).mp h)

theorem shared_policy_false_positive :
    (∀ a : Allocator Loc, Sees (extend compareAgain (fixed a bothFlags)) bothFlags) ∧
    ¬ Triple (Atom (Function.curry bothFlags.has)) (Loc := Loc) compareAgain (Lower (AtRow (flagRow true))) := by
  refine ⟨uniform_exact,?_⟩
  intro t
  have h := (sat_iff mismatched_exact _).mp (t.run same_visible_input both_real)
  have e : flagRow true = flagRow false := lower_atRow.mp h
  simp [flagRow] at e

/-- Direct check of scope: a witness per row is not a shared witness. -/
theorem row_not_group :
    Upper (Atom (fun v _ => ∃ w, v = w)) (bothFlags (Loc := Loc)) ∧
    ¬ Alt (fun w => Upper (Atom (fun v _ => v = w))) (bothFlags (Loc := Loc)) := by
  refine ⟨upper_atom.mpr (fun _ _ => ⟨_,rfl⟩),?_⟩
  rintro ⟨w,e⟩
  have t : Value.bool (Loc := Loc) true = w := upper_atom.mp e (x := flagRow true) ⟨true,rfl⟩
  have f : Value.bool (Loc := Loc) false = w := upper_atom.mp e (x := flagRow false) ⟨false,rfl⟩
  have k := t.trans f.symm
  simp at k

theorem empty_condition :
    Cond (fun v h => (v,h) = flagRow true) (fun _ => False) (Group.one (flagRow (Loc := Loc) false)) ∧
      ¬ Lower (AtRow (flagRow true)) (Group.one (flagRow (Loc := Loc) false)) := by
  have dis : flagRow (Loc := Loc) false ≠ flagRow true := by simp [flagRow]
  constructor
  · intro s h
    obtain ⟨x,hx⟩ := s.live
    obtain ⟨l,r⟩ := (h x).mp hx
    exact dis ((show x = flagRow false from l).symm.trans r)
  · intro k; exact dis (show flagRow true = flagRow false from lower_atRow.mp k).symm

end
end CSL.Requery
