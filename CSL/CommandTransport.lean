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

/-- Transform one whole execution family. Input and output heap
maps can differ, for example when a caller resets its private cell.
There is one matching policy per input occurrence for the entire run. -/
theorem Triple.pull_image {f k : Cmd Loc} (t : Triple A k B)
    (input output : Heap Loc → Heap Loc)
    (pre : ∀ r, P r → A (r.image input)) (post : ∀ r, B (r.image output) → Q r)
    (matchRun : ∀ h a, ∃ b, ∀ z, k (input h) b z ↔ ∃ w, f h a w ∧ z = w.map output) :
    Triple P f Q := by
  obtain ⟨policy,step⟩ := Classical.axiomOfChoice (fun p : Heap Loc × Allocator Loc =>
    matchRun p.1 p.2)
  rintro X ⟨r,m,p⟩
  let Y : Collect Loc (Heap Loc) := fun b z =>
    ∃ a h, X a (some h) ∧ b = policy (h,a) ∧ z = some (input h)
  have move {h a} (x : X a (some h)) : Y (policy (h,a)) (some (input h)) :=
    ⟨a,h,x,rfl,rfl⟩
  have initial : Sees Y (r.image input) := by
    constructor
    · rintro ⟨_,_,_,_,_,e⟩; cases e
    · intro g
      constructor
      · rintro ⟨_,a,x,v,_,e⟩
        exact ⟨x,seen m v,Option.some.inj e⟩
      · rintro ⟨h,v,rfl⟩
        obtain ⟨a,x⟩ := origin m v
        exact ⟨_,move x⟩
  obtain ⟨u,out,q⟩ := t.run initial (pre r p)
  let ok := fun g => ∃ a h, X a (some h) ∧ f h a (some g)
  have exactImage (y : Heap Loc) : u.has y ↔ ∃ g, ok g ∧ y = output g := by
    rw [exit_iff out]
    constructor
    · rintro ⟨b,z,⟨a,h,x,rfl,k⟩,o⟩
      cases Option.some.inj k
      obtain ⟨(_|g),v,e⟩ := (step (h,a) _).mp o
      · cases e
      exact ⟨g,⟨a,h,x,v⟩,Option.some.inj e⟩
    · rintro ⟨g,⟨a,h,x,v⟩,rfl⟩
      exact ⟨_,_,move x,(step (h,a) _).mpr ⟨_,v,rfl⟩⟩
  obtain ⟨y,k⟩ := u.live
  obtain ⟨g,v,_⟩ := (exactImage y).mp k
  let localOut : Group (Heap Loc) := ⟨ok,g,v⟩
  refine ⟨localOut,sees_extend m ?_ (fun _ => Iff.rfl),post localOut ?_⟩
  · intro a h x bad
    exact step_safe out (move x) ((step (h,a) none).mpr ⟨none,bad,rfl⟩)
  · have eq : u = localOut.image output := Group.ext exactImage
    rwa [← eq]

/-- To recover a local contract it suffices to transport the input and
reflect the output on images. The policy of every actual row travels
with it. No inverse or surjectivity on policies is used. -/
theorem Source.pull (src : Source c) (s : Embedding Loc) (ι : Fin n → Loc)
    (pre : ∀ r, P r → A (r.image s.heap)) (post : ∀ r, B (r.image s.heap) → Q r)
    (t : Triple A (c (s.loc ∘ ι)) B) : Triple P (c ι) Q := by
  apply Triple.pull_image t s.heap s.heap pre post
  exact fun h a => ⟨s.policy a,src.embed s ι h a⟩

private theorem pull_contract (src : Source c) (s : Permutation Loc) (ι : Fin n → Loc)
    (pre : ∀ r, P r ↔ A (r.image s.heap)) (post : ∀ r, Q r ↔ B (r.image s.heap))
    (t : Triple A (c (s.loc ∘ ι)) B) : Triple P (c ι) Q :=
  src.pull s.embedding ι (fun r => (pre r).mp) (fun r => (post r).mpr) t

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
