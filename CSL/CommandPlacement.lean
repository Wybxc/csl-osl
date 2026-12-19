import CSL.CommandEmbedding
import CSL.Offers
import CSL.Capability

/-! Put the entire address space beside one finite caller heap.
The distinguished addresses stay fixed. A countable sequence of
fresh identities suffices even for uncountable address spaces. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- An ordinary heap predicate. It bounds keys as well as stored
addresses at any depth, including dangling pointers. -/
def within (xs : List Loc) : HProp Loc := fun h =>
  ∀ p v, h.get p = some v → p ∈ xs ∧
    ∀ j : Loc → Loc, (∀ x ∈ xs, j x = x) → v.mapLoc j = v

namespace Embedding
/-- Shift a single infinite sequence by one, fixing everything else. -/
private theorem avoid_one (xs : List Loc) (p : Loc) (free : p ∉ xs) :
    ∃ j : Loc → Loc, Function.Injective j ∧ (∀ x ∈ xs, j x = x) ∧ ∀ y, j y ≠ p := by
  obtain ⟨r,away,diff⟩ := InfiniteLoc.distinct (p :: xs)
  have sep (n) : r n ≠ p ∧ r n ∉ xs := by simpa using away n
  let u : Nat → Loc := fun n => match n with | 0 => p | i+1 => r i
  have inj : Function.Injective u := by
    intro i k e
    cases i <;> cases k
    · rfl
    · exact ((sep _).1 e.symm).elim
    · exact ((sep _).1 e).elim
    · rename_i i k
      rcases Nat.lt_trichotomy i k with h|h|h
      · exact (diff _ _ h e).elim
      · rw [h]
      · exact (diff _ _ h e.symm).elim
  let j := fun y => if h : ∃ n, y = u n then u (h.choose+1) else y
  have move (n : Nat) : j (u n) = u (n+1) := by
    have h : ∃ i, u n = u i := ⟨_,rfl⟩
    simp only [j,dite_eq_left h,← inj h.choose_spec]
  have fix (y) (h : ¬ ∃ n, y = u n) : j y = y := dite_eq_right h
  refine ⟨j,?_,?_,?_⟩
  · intro x y e
    by_cases a : ∃ n, x = u n
    · obtain ⟨n,rfl⟩ := a
      rw [move] at e
      by_cases b : ∃ i, y = u i
      · obtain ⟨i,rfl⟩ := b
        rw [move] at e
        rw [Nat.succ.inj (inj e)]
      · rw [fix y b] at e
        exact (b ⟨n+1,e.symm⟩).elim
    · rw [fix x a] at e
      by_cases b : ∃ i, y = u i
      · obtain ⟨i,rfl⟩ := b
        rw [move] at e
        exact (a ⟨i+1,e⟩).elim
      · rwa [fix y b] at e
  · intro x t
    apply fix
    rintro ⟨(_|n),rfl⟩
    · exact free t
    · exact (sep n).2 t
  · intro y
    by_cases h : ∃ n, y = u n
    · obtain ⟨n,rfl⟩ := h
      rw [move]
      exact (sep n).1
    · rw [fix y h]
      exact fun e => h ⟨0,e⟩

private theorem avoid (xs ys : List Loc) (free : ∀ p ∈ xs, p ∉ ys) :
    ∃ j : Loc → Loc, Function.Injective j ∧ (∀ x ∈ xs, j x = x) ∧ ∀ y, j y ∉ ys := by
  induction ys with
  | nil => exact ⟨id,fun _ _ => id,fun _ _ => rfl,by simp⟩
  | cons p ys ih =>
    obtain ⟨i,inj,old,miss⟩ := ih (fun x t u => free x t (List.mem_cons_of_mem _ u))
    by_cases mem : p ∈ ys
    · exact ⟨i,inj,old,fun x t => miss x (by
        rcases List.mem_cons.mp t with h|h
        · rwa [h]
        · exact h)⟩
    obtain ⟨j,one,keep,absent⟩ := avoid_one (xs ++ ys) p (by
      simp only [List.mem_append,not_or]
      exact ⟨fun u => free p u List.mem_cons_self,mem⟩)
    refine ⟨j ∘ i,fun _ _ e => inj (one e),fun x t => ?_,?_⟩
    · simp only [Function.comp_apply,old x t,keep x (List.mem_append.mpr (.inl t))]
    · intro y t
      rcases List.mem_cons.mp t with h|h
      · exact absent (i y) h
      · have equal := keep _ (List.mem_append.mpr (.inr h))
        exact miss y ((one equal) ▸ h)

/-- The caller frame is present in every placed heap. At the named
boundaries the original local heap is preserved without renaming. -/
theorem beside (xs : List Loc) (f : Heap Loc) (available : ∀ p ∈ xs, f.get p = none) :
    ∃ s : Embedding Loc, (∀ p ∈ xs, s.loc p = p) ∧
      (∀ h, within xs h → s.heap h = h.join f) ∧
      ∀ h p v, f.get p = some v → (s.heap h).get p = some v := by
  obtain ⟨ys,bound⟩ := f.finite
  let keys := ys.filter fun y => decide (f.get y ≠ none)
  obtain ⟨j,inj,fix,away⟩ := avoid xs keys (by
    intro p member
    simp [keys,available p member])
  have clear (p) : f.get (j p) = none := by
    by_cases e : j p ∈ ys
    · simpa [keys,e] using away p
    · exact bound _ e
  let atKey := fun (h : Heap Loc) y => if w : ∃ p, y = j p then
      (h.get w.choose).map (Value.mapLoc j) else f.get y
  have get (h p) : atKey h (j p) = (h.get p).map (Value.mapLoc j) := by
    have w : ∃ x, j p = j x := ⟨_,rfl⟩
    simp only [atKey,dite_eq_left w,← inj w.choose_spec]
  let insert (h : Heap Loc) : Heap Loc := {
    get := atKey h
    finite := by
      obtain ⟨zs,old⟩ := h.finite
      refine ⟨zs.map j ++ ys,?_⟩
      intro y m
      simp only [List.mem_append,not_or] at m
      by_cases w : ∃ x, y = j x
      · obtain ⟨p,rfl⟩ := w
        rw [get,old p (fun u => m.1 (List.mem_map.mpr ⟨p,u,rfl⟩))]; rfl
      · exact (dite_eq_right w).trans (bound y m.2) }
  have put (h : Heap Loc) (p v) :
      insert (h.put p v) = (insert h).put (j p) (v.map (Value.mapLoc j)) := by
    apply Heap.ext
    intro y
    by_cases w : ∃ x, y = j x
    · obtain ⟨x,rfl⟩ := w
      by_cases eq : x = p
      · subst x; simp [insert,get]
      · rw [Heap.get_other _ _ (fun e => eq (inj e))]
        simp only [insert,get,Heap.get_other _ _ eq]
    · rw [Heap.get_other _ _ (fun e => w ⟨p,e⟩)]
      simp only [insert,atKey,dite_eq_right w]
  have keep (h : Heap Loc) (y v) (m : f.get y = some v) : (insert h).get y = some v := by
    have w : ¬ ∃ p, y = j p := by
      rintro ⟨p,rfl⟩
      rw [clear] at m; cases m
    exact (dite_eq_right w).trans m
  refine ⟨⟨j,inj,insert,get,put⟩,fix,?_,keep⟩
  intro h localData
  have off (p : Loc) (t : p ∉ xs) : h.get p = none := by
    cases u : h.get p with
    | none => rfl
    | some v => exact (t (localData p v u).1).elim
  apply Heap.ext
  intro y
  change atKey h y = (h.get y).or (f.get y)
  by_cases a : y ∈ xs
  · have g := get h y
    rw [fix _ a] at g
    rw [g,available y a]
    cases u : h.get y with
    | none => rfl
    | some v => exact congrArg some ((localData y v u).2 j fix)
  rw [off _ a]
  by_cases w : ∃ x, y = j x
  · obtain ⟨p,rfl⟩ := w
    have b : p ∉ xs := fun e => a (by rwa [fix p e])
    rw [get,off p b,clear]; rfl
  · exact dite_eq_right w

end Embedding
end
end CSL.Cmd
