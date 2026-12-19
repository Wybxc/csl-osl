import CSL.Renaming
import CSL.CommandEmbedding

/-! Inverse pairs of functions on the location type. The involutions
used by the earlier value-returning interface are a special case.
These maps act only in proofs, never as source expressions. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type}

structure Permutation (Loc : Type) where
  loc : Loc → Loc
  back : Loc → Loc
  back_loc : ∀ p, back (loc p) = p
  loc_back : ∀ p, loc (back p) = p

namespace Permutation
attribute [simp] back_loc loc_back
variable (s : Permutation Loc)

def inv : Permutation Loc := ⟨s.back,s.loc,s.loc_back,s.back_loc⟩

@[simp] theorem inv_loc (p) : s.inv.loc p = s.back p := rfl
@[simp] theorem inv_inv : s.inv.inv = s := rfl

abbrev act := Value.mapLoc s.loc

@[simp] theorem undo (v : Value Loc) : s.inv.act (s.act v) = v := by
  induction v <;> simp_all

@[simp] theorem redo (v : Value Loc) : s.act (s.inv.act v) = v :=
  s.inv.undo v

@[simp] theorem act_eq (u v : Value Loc) : s.act u = s.act v ↔ u = v :=
  ⟨fun e => by simpa using congrArg s.inv.act e,congrArg _⟩

variable [InfiniteLoc Loc]

def heap (h : Heap Loc) : Heap Loc where
  get p := (h.get (s.back p)).map s.act
  finite := by
    obtain ⟨xs,hx⟩ := h.finite
    refine ⟨xs.map s.loc,fun p hp => ?_⟩
    have n : s.back p ∉ xs := fun e => hp (List.mem_map.mpr ⟨_,e,s.loc_back p⟩)
    rw [hx _ n]; rfl

@[simp] theorem get (h : Heap Loc) (p : Loc) :
    (s.heap h).get (s.loc p) = (h.get p).map s.act := by simp [heap]

@[simp] theorem undo_heap (h : Heap Loc) : s.inv.heap (s.heap h) = h := by
  apply Heap.ext
  intro p
  change ((s.heap h).get (s.loc p)).map s.inv.act = _
  rw [get]; cases h.get p <;> simp

@[simp] theorem redo_heap (h : Heap Loc) : s.heap (s.inv.heap h) = h :=
  s.inv.undo_heap h

theorem put (h : Heap Loc) (p : Loc) (v : Option (Value Loc)) :
    s.heap (h.put p v) = (s.heap h).put (s.loc p) (v.map s.act) := by
  apply Heap.ext
  intro q
  by_cases e : q = s.loc p
  · subst q; simp
  have ne : s.back q ≠ p := fun d => e ((s.loc_back q).symm.trans (congrArg s.loc d))
  rw [Heap.get_other _ _ e]
  change ((h.put p v).get (s.back q)).map s.act = _
  rw [Heap.get_other _ _ ne]; rfl

def embedding : Embedding Loc where
  loc := s.loc
  inj := by intro x y e; simpa using congrArg s.back e
  heap := s.heap
  get := s.get
  put := s.put

def policy (a : Allocator Loc) : Allocator Loc where
  offers h p := a.offers (s.inv.heap h) (s.back p)
  ready h := by
    obtain ⟨p,hp⟩ := a.ready (s.inv.heap h)
    exact ⟨s.loc p,by rw [back_loc]; exact hp⟩
  clear := by
    intro h p hp
    have e := a.clear hp
    rw [← inv_loc,get] at e
    cases u : h.get p <;> simp_all

@[simp] theorem offers (a : Allocator Loc) (h : Heap Loc) (p : Loc) :
    (s.policy a).offers (s.heap h) (s.loc p) ↔ a.offers h p := by simp [policy]

private theorem policy_ext {a b : Allocator Loc} (e : a.offers = b.offers) : a = b := by
  cases a; cases b
  cases e
  rfl

@[simp] theorem embedding_policy (a : Allocator Loc) : s.embedding.policy a = s.policy a := by
  apply policy_ext
  funext h p
  apply propext
  obtain ⟨g,rfl⟩ : ∃ g, h = s.heap g := ⟨_,(s.redo_heap h).symm⟩
  change (s.embedding.policy a).offers (s.embedding.heap g) p ↔ _
  rw [Embedding.offers]
  constructor
  · rintro ⟨q,m,rfl⟩
    exact (s.offers ..).mpr m
  · intro m
    exact ⟨s.back p,(s.offers ..).mp (by simpa), (s.loc_back p).symm⟩

@[simp] theorem undo_policy (a : Allocator Loc) : s.inv.policy (s.policy a) = a := by
  apply policy_ext
  funext h p
  change a.offers (s.inv.heap (s.heap h)) (s.back (s.loc p)) = _
  rw [s.undo_heap,s.back_loc]

@[simp] theorem redo_policy (a : Allocator Loc) : s.policy (s.inv.policy a) = a :=
  s.inv.undo_policy a

@[simp] theorem heap_eq (h f : Heap Loc) : s.heap h = s.heap f ↔ h = f :=
  ⟨fun e => by simpa using congrArg s.inv.heap e,congrArg _⟩

@[simp] theorem emp : s.heap Heap.emp = Heap.emp := by
  apply Heap.ext
  intro p
  simp [heap]

@[simp] theorem cell (p : Loc) (v : Value Loc) :
    s.heap (Heap.cell p v) = Heap.cell (s.loc p) (s.act v) := by
  simp only [Heap.cell,s.put,s.emp,Option.map_some]

theorem join (h f : Heap Loc) :
    s.heap (h.join f) = (s.heap h).join (s.heap f) := by
  apply Heap.ext
  intro p
  simp only [heap,Heap.join]
  cases h.get (s.back p) <;> rfl

@[simp] theorem disjoint (h f : Heap Loc) :
    (s.heap h).disj (s.heap f) ↔ h.disj f := by
  constructor
  · intro d p
    simpa using d (s.loc p)
  · intro d p
    simpa [heap] using d (s.back p)

/-- The policy used in the local simulation is transported with the
frame. The equality also holds at overlapping heaps. -/
theorem policy_down (a : Allocator Loc) (f : Heap Loc) :
    s.policy (a.down f) = (s.policy a).down (s.heap f) := by
  apply policy_ext
  funext g q
  obtain ⟨h,rfl⟩ : ∃ h, g = s.heap h := ⟨_,(s.redo_heap g).symm⟩
  obtain ⟨p,rfl⟩ : ∃ p, q = s.loc p := ⟨_,(s.loc_back q).symm⟩
  apply propext
  rw [s.offers]
  by_cases d : h.disj f
  · rw [Allocator.down_offers a d,
      Allocator.down_offers _ ((s.disjoint h f).mpr d),← s.join,s.offers]
  · simp [Allocator.down,Allocator.allFree,d]

/-- A transposition or any other involution supplies its own inverse. -/
def ofInvolution (t : HeapLang.Renaming Loc) : Permutation Loc :=
  ⟨t.loc,t.loc,t.loc_loc,t.loc_loc⟩

variable (t : HeapLang.Renaming Loc)

omit [InfiniteLoc Loc] in
@[simp] theorem of_loc : (ofInvolution t).loc = t.loc := rfl

omit [InfiniteLoc Loc] in
@[simp] theorem of_act : (ofInvolution t).act = t.act := by
  funext v
  induction v <;> simp_all [ofInvolution]

@[simp] theorem of_heap : (ofInvolution t).heap = t.heap := by
  funext h
  apply Heap.ext
  intro p
  change (h.get (t.loc p)).map (ofInvolution t).act = _
  rw [of_act]; rfl

@[simp] theorem of_policy : (ofInvolution t).policy = t.policy := by
  funext a
  apply policy_ext
  funext h p
  change a.offers ((ofInvolution t).heap h) (t.loc p) = _
  rw [of_heap]; rfl

end Permutation
end
end CSL.Cmd
