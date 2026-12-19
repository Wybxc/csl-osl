import CSL.CommandRenaming
import CSL.Opacity

/-! Static wiring is part of a command's interface. Two instances have
the same address names up to a bijection exactly when they agree on
aliasing. To move a contract, rename the assertions and every policy
incidence as well. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} {n : Nat}

namespace Permutation

/-- Match the first m ports. The next swap fixes every old image
unless that port denotes the very same address. -/
private theorem prefix_match (ι κ : Fin n → Loc)
    (aliases : ∀ i j, ι i = ι j ↔ κ i = κ j) (m : Nat) :
    ∃ s : Permutation Loc, ∀ i : Fin n, i.val < m → s.loc (ι i) = κ i := by
  induction m with
  | zero => exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,by intro i u; omega⟩
  | succ m ih =>
    obtain ⟨s,old⟩ := ih
    by_cases small : m < n
    · let j : Fin n := ⟨m,small⟩
      let t := HeapLang.swap (s.loc (ι j)) (κ j)
      let u : Permutation Loc := ⟨t.loc ∘ s.loc,s.back ∘ t.loc,
        by intro x; simp,by intro x; simp⟩
      refine ⟨u,?_⟩
      intro i v
      change t.loc (s.loc (ι i)) = κ i
      by_cases a : ι i = ι j
      · rw [a,(aliases i j).mp a]
        exact HeapLang.swap_left _ _
      · have diff : i ≠ j := fun e => a (congrArg ι e)
        have seen := old i (by have : i.val ≠ m := fun e => diff (Fin.ext e); omega)
        have one : s.loc (ι i) ≠ s.loc (ι j) := fun e =>
          a (by simpa using congrArg s.back e)
        have two : s.loc (ι i) ≠ κ j := fun e =>
          a ((aliases i j).mpr (seen.symm.trans e))
        simp only [t,HeapLang.swap,ite_eq_right one,ite_eq_right two]
        exact seen
    · exact ⟨s,fun i _ => old i (by omega)⟩

theorem ports_iff (ι κ : Fin n → Loc) :
    (∃ s : Permutation Loc, s.loc ∘ ι = κ) ↔ ∀ i j, ι i = ι j ↔ κ i = κ j := by
  constructor
  · rintro ⟨s,rfl⟩ i j
    exact ⟨congrArg s.loc,fun e => by simpa [Function.comp] using congrArg s.back e⟩
  · intro aliases
    obtain ⟨s,m⟩ := prefix_match ι κ aliases n
    exact ⟨s,funext fun i => m i i.isLt⟩

variable [InfiniteLoc Loc] (s : Permutation Loc)

@[simp] theorem undo_group (r : Group (Heap Loc)) :
    (r.image s.heap).image s.inv.heap = r := by
  apply Group.ext
  intro h
  constructor
  · rintro ⟨_,⟨_,m,rfl⟩,rfl⟩
    simpa
  · intro m
    exact ⟨_,⟨h,m,rfl⟩,(s.undo_heap _).symm⟩

@[simp] theorem redo_group (r : Group (Heap Loc)) :
    (r.image s.inv.heap).image s.heap = r := s.inv.undo_group r

end Permutation

variable [InfiniteLoc Loc] {P Q A B : HCtx Loc} {c : (Fin n → Loc) → Cmd Loc}

private theorem pull_contract (src : Source c) (s : Permutation Loc) (ι : Fin n → Loc)
    (pre : ∀ r, P r ↔ A (r.image s.heap)) (post : ∀ r, Q r ↔ B (r.image s.heap))
    (t : Triple A (c (s.loc ∘ ι)) B) : Triple P (c ι) Q := by
  rintro X ⟨r,m,p⟩
  let Y : Collect Loc (Heap Loc) := fun a z => X (s.inv.policy a) (z.map s.inv.heap)
  have move {h a} (x : X a (some h)) : Y (s.policy a) (some (s.heap h)) := by
    simpa only [Y,Option.map_some,Permutation.undo_policy,Permutation.undo_heap]
  have input : Sees Y (r.image s.heap) := by
    constructor
    · rintro ⟨a,v⟩
      exact m.safe ⟨s.inv.policy a,v⟩
    · intro g
      constructor
      · rintro ⟨a,v⟩
        exact ⟨_,seen m (a := s.inv.policy a) (x := s.inv.heap g) v,(s.redo_heap g).symm⟩
      · rintro ⟨h,v,rfl⟩
        obtain ⟨a,x⟩ := origin m v
        exact ⟨_,move x⟩
  obtain ⟨u,out,q⟩ := t.run input ((pre _).mp p)
  refine ⟨u.image s.inv.heap,sees_extend m ?_ ?_,(post _).mpr (by simpa)⟩
  · intro a h x bad
    exact step_safe out (move x) ((src.permute s ι h a none).mp bad)
  · intro g
    constructor
    · rintro ⟨y,v,rfl⟩
      obtain ⟨a,h,x,z⟩ := (exit_iff out y).mp v
      exact ⟨s.inv.policy a,s.inv.heap h,x,
        (src.permute s ι _ _ _).mpr (by simpa)⟩
    · rintro ⟨a,h,x,z⟩
      exact ⟨_,(exit_iff out _).mpr
        ⟨_,_,move x,(src.permute s ι h a (some g)).mp z⟩,(s.undo_heap _).symm⟩

/-- The two assertions need only commute with this particular
renaming. Arbitrary predicates that refer to fixed addresses need
not have that property. -/
theorem Source.triple_iff (src : Source c) (s : Permutation Loc) (ι : Fin n → Loc)
    (pre : ∀ r, P r ↔ A (r.image s.heap)) (post : ∀ r, Q r ↔ B (r.image s.heap)) :
    Triple P (c ι) Q ↔ Triple A (c (s.loc ∘ ι)) B := by
  refine ⟨?_,pull_contract src s ι pre post⟩
  intro t
  refine pull_contract (P := A) (Q := B) (A := P) (B := Q) src s.inv (s.loc ∘ ι) ?_ ?_ ?_
  · intro r; simpa using (pre (r.image s.inv.heap)).symm
  · intro r; simpa using (post (r.image s.inv.heap)).symm
  · have cancel : s.inv.loc ∘ (s.loc ∘ ι) = ι := funext fun i => s.back_loc _
    rwa [cancel]

end
end CSL.Cmd
