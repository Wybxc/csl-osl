import Std

/-! Locations are arbitrary identities. A finite heap has a fresh location.
No enumeration, order or computational equality on locations is required. -/
namespace CSL
noncomputable section
open Classical

abbrev SetOf (A : Type) := A → Prop

class InfiniteLoc (Loc : Type) : Prop where
  fresh : ∀ xs : List Loc, ∃ p, p ∉ xs

/-- The only runtime value type. Pairs may hold locations at any depth. -/
inductive Value (Loc : Type) where
  | unit
  | int (n : Int)
  | bool (b : Bool)
  | loc (p : Loc)
  | pair (x y : Value Loc)

structure Heap (Loc : Type) [InfiniteLoc Loc] where
  get : Loc → Option (Value Loc)
  finite : ∃ xs : List Loc, ∀ p, p ∉ xs → get p = none

variable {Loc : Type} [InfiniteLoc Loc]

namespace Heap

@[ext] theorem ext {h k : Heap Loc} (e : ∀ p, h.get p = k.get p) : h = k := by
  cases h; cases k; cases funext e; rfl

def emp : Heap Loc := ⟨fun _ => none, [], fun _ _ => rfl⟩

def put (h : Heap Loc) (p : Loc) (v : Option (Value Loc)) : Heap Loc where
  get q := if q = p then v else h.get q
  finite := by
    obtain ⟨s, hs⟩ := h.finite
    refine ⟨p :: s, fun q hq => ?_⟩
    simp only [List.mem_cons, not_or] at hq
    rw [ite_eq_right hq.1, hs q hq.2]

def cell (p : Loc) (w : Value Loc) := emp.put p (some w)

def disj (h f : Heap Loc) := ∀ p, h.get p = none ∨ f.get p = none

/-- Total notation; we use the union as a resource operation only under `disj`. -/
def join (h f : Heap Loc) : Heap Loc where
  get p := (h.get p).or (f.get p)
  finite := by
    obtain ⟨s, hs⟩ := h.finite
    obtain ⟨t, ht⟩ := f.finite
    refine ⟨s ++ t, fun p hp => ?_⟩
    simp only [List.mem_append, not_or] at hp
    rw [hs p hp.1, ht p hp.2]; rfl

@[simp] theorem get_emp (p : Loc) : emp.get p = none := rfl
@[simp] theorem get_put (h : Heap Loc) (p : Loc) (v : Option (Value Loc)) :
    (h.put p v).get p = v := ite_eq_left rfl
theorem get_other (h : Heap Loc) {p q : Loc} (v : Option (Value Loc)) (hne : q ≠ p) :
    (h.put p v).get q = h.get q := ite_eq_right hne
@[simp] theorem get_cell (p : Loc) (v : Value Loc) : (cell p v).get p = some v := get_put ..
@[simp] theorem put_put (h : Heap Loc) (p : Loc) (v w : Option (Value Loc)) :
    (h.put p v).put p w = h.put p w := by
  apply Heap.ext; intro q
  by_cases e : q = p
  · subst q; simp
  · simp only [get_other _ _ e]
theorem put_same {h : Heap Loc} {p : Loc} {v : Option (Value Loc)} (e : h.get p = v) :
    h.put p v = h := by
  apply Heap.ext; intro q
  by_cases a : q = p
  · subst q; rw [get_put, e]
  · exact get_other _ _ a

@[simp] theorem emp_join (h : Heap Loc) : emp.join h = h := by ext; rfl
@[simp] theorem join_emp (h : Heap Loc) : h.join emp = h := by
  apply Heap.ext; intro p; change (h.get p).or none = h.get p; cases h.get p <;> rfl
@[simp] theorem emp_disj (h : Heap Loc) : emp.disj h := fun _ => .inl rfl
@[simp] theorem disj_emp (h : Heap Loc) : h.disj emp := fun _ => .inr rfl
theorem disj.symm {h f : Heap Loc} (d : h.disj f) : f.disj h := fun p => (d p).symm
theorem join_comm {h f : Heap Loc} (d : h.disj f) : h.join f = f.join h := by
  apply Heap.ext; intro p; change (h.get p).or (f.get p) = (f.get p).or (h.get p)
  rcases d p with e | e
  · rw [e]; cases f.get p <;> rfl
  · rw [e]; cases h.get p <;> rfl
theorem join_assoc (h f g : Heap Loc) : (h.join f).join g = h.join (f.join g) := by
  ext p; unfold join; dsimp; cases h.get p <;> rfl
@[simp] theorem join_none (h f : Heap Loc) (p : Loc) :
    (h.join f).get p = none ↔ h.get p = none ∧ f.get p = none := by
  change (h.get p).or (f.get p) = none ↔ _
  cases h.get p <;> simp
theorem disj_join (h f g : Heap Loc) :
    h.disj (f.join g) ↔ h.disj f ∧ h.disj g := by
  simp only [disj, join_none, or_and_left, forall_and]
theorem join_owned {h f : Heap Loc} {p : Loc} {v : Value Loc} (e : h.get p = some v) :
    (h.join f).get p = some v := by
  change (h.get p).or _ = _; rw [e]; rfl
theorem disj.put {h f : Heap Loc} (d : h.disj f) {p : Loc} (e : f.get p = none)
    (w : Option (Value Loc)) : (h.put p w).disj f := by
  intro q
  by_cases a : q = p
  · exact .inr (a ▸ e)
  · rw [get_other _ _ a]; exact d q
theorem put_join {h f : Heap Loc} {p : Loc} (e : f.get p = none) (w : Option (Value Loc)) :
    (h.join f).put p w = (h.put p w).join f := by
  apply Heap.ext; intro q
  by_cases a : q = p
  · subst q; rw [get_put]; change w = ((h.put p w).get p).or (f.get p)
    rw [get_put, e]; cases w <;> rfl
  · rw [get_other _ _ a]
    change (h.get q).or _ = ((h.put p w).get q).or _
    rw [get_other _ _ a]

theorem fresh (h : Heap Loc) : ∃ p, h.get p = none := by
  obtain ⟨s, hs⟩ := h.finite
  obtain ⟨p, hp⟩ := InfiniteLoc.fresh s
  exact ⟨p, hs p hp⟩
end Heap

structure Allocator (Loc : Type) [InfiniteLoc Loc] where
  offers : Heap Loc → SetOf Loc
  ready : ∀ h, ∃ p, offers h p
  clear : ∀ ⦃h p⦄, offers h p → h.get p = none

namespace Allocator
def allFree : Allocator Loc := ⟨fun h p => h.get p = none, Heap.fresh, fun _ _ e => e⟩

def down (a : Allocator Loc) (f : Heap Loc) : Allocator Loc where
  offers h := if h.disj f then a.offers (h.join f) else allFree.offers h
  ready h := by
    split
    · exact a.ready _
    · exact allFree.ready _
  clear := by
    intro h p; split
    · exact fun e => ((Heap.join_none ..).mp (a.clear e)).1
    · exact fun e => e

theorem down_offers (a : Allocator Loc) {h f : Heap Loc} (d : h.disj f) :
    (a.down f).offers h = a.offers (h.join f) := ite_eq_left d
end Allocator
end
end CSL
