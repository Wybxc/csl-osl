import CSL.Heap

/-! Putting a private heap in another heap, possibly with additional
cells outside the address image. All maps here are proof parameters.
They are unavailable to operands and commands. -/
namespace CSL
noncomputable section
open Classical
variable {Loc : Type}

@[simp] def Value.mapLoc (f : Loc → Loc) : Value Loc → Value Loc
  | .unit => .unit
  | .int i => .int i
  | .bool b => .bool b
  | .loc p => .loc (f p)
  | .pair u v => .pair (mapLoc f u) (mapLoc f v)

theorem Value.mapLoc_injective {f : Loc → Loc} (inj : Function.Injective f) :
    Function.Injective (Value.mapLoc f) := by
  have one (p q) : f p = f q ↔ p = q := ⟨fun h => inj h,congrArg _⟩
  intro x
  induction x with
  | pair x y left right =>
    rintro (_|_|_|_|⟨u,v⟩) h <;> simp at h
    rw [left h.1,right h.2]
  | _ => intro z; cases z <;> simp [one]

namespace Cmd
variable [InfiniteLoc Loc]

/-- A placement respects lookups and updates of the image. There is no
surjectivity requirement on addresses or on heaps. -/
structure Embedding (Loc : Type) [InfiniteLoc Loc] where
  loc : Loc → Loc
  inj : Function.Injective loc
  heap : Heap Loc → Heap Loc
  get : ∀ h p, (heap h).get (loc p) = (h.get p).map (Value.mapLoc loc)
  put : ∀ h p v, heap (h.put p v) = (heap h).put (loc p) (v.map (Value.mapLoc loc))

namespace Embedding
attribute [simp] get
variable (s : Embedding Loc)

@[simp] theorem value_eq (x y : Value Loc) :
    x.mapLoc s.loc = y.mapLoc s.loc ↔ x = y :=
  ⟨fun t => Value.mapLoc_injective s.inj t,congrArg _⟩

theorem heap_inj : Function.Injective s.heap := by
  intro x y e
  apply Heap.ext
  intro p
  have h := congrArg (fun u => Heap.get u (s.loc p)) e
  simp only [get] at h
  exact Option.map_injective (Value.mapLoc_injective s.inj) h

/-- Supply exactly the moved offers on placed heaps. Off the image,
any nonempty set of free addresses suffices. -/
def policy (a : Allocator Loc) : Allocator Loc where
  offers g y := if w : ∃ h, g = s.heap h then
      ∃ p, a.offers w.choose p ∧ y = s.loc p
    else g.get y = none
  ready g := by
    split
    · rename_i w
      obtain ⟨p,u⟩ := a.ready w.choose
      exact ⟨_,p,u,rfl⟩
    · exact Heap.fresh g
  clear := by
    intro g y t
    split at t
    · rename_i w
      obtain ⟨p,u,rfl⟩ := t
      rw [w.choose_spec,s.get,a.clear u]; rfl
    · exact t

theorem offers (a : Allocator Loc) (h : Heap Loc) (y : Loc) :
    (s.policy a).offers (s.heap h) y ↔ ∃ p, a.offers h p ∧ y = s.loc p := by
  have w : ∃ g, s.heap h = s.heap g := ⟨_,rfl⟩
  simp only [policy,dite_eq_left w,← s.heap_inj w.choose_spec]

end Embedding
end Cmd
end
end CSL
