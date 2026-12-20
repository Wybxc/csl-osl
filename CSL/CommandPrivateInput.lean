import CSL.CommandUnframe

/-! Rename the entire input group away from the test root.
The input may have no common finite support. There is no need to
change the wiring, choose an address in the program, or classify
locations by their representations. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {d : Loc}

/-- A pure address renaming and the very same renaming with
a fixed frame. The frame contents can point anywhere. -/
theorem Embedding.reserve {xs : List Loc} (f : Heap Loc)
    (free : ∀ p ∈ xs, f.get p = none) :
    ∃ s t : Embedding Loc, (∀ x ∈ xs, s.loc x = x) ∧ s.heap Heap.emp = Heap.emp ∧
      (∀ x, f.get (s.loc x) = none) ∧ t.loc = s.loc ∧
      (∀ h, (s.heap h).disj f) ∧ ∀ h, t.heap h = (s.heap h).join f := by
  classical
  obtain ⟨t,fix,place,keep⟩ := Embedding.beside xs f free
  have off (x) : f.get (t.loc x) = none := by
    cases e : f.get (t.loc x) with
    | none => rfl
    | some v =>
      have impossible := keep Heap.emp _ _ e
      simp at impossible
  let strip := fun h => (⟨fun p => if f.get p = none then (t.heap h).get p else none,by
    obtain ⟨ys,ok⟩ := (t.heap h).finite
    exact ⟨ys,fun p i => by simp [ok p i]⟩⟩ : Heap Loc)
  have get (h p) : (strip h).get (t.loc p) = (h.get p).map (Value.mapLoc t.loc) :=
    (ite_eq_left (off p)).trans (t.get h p)
  have put (h p v) :
      strip (h.put p v) = (strip h).put (t.loc p) (v.map (Value.mapLoc t.loc)) := by
    apply Heap.ext
    intro y
    by_cases e : y = t.loc p
    · subst y; rw [get,Heap.get_put,Heap.get_put]
    · rw [Heap.get_other _ _ e]
      simp only [strip,t.put,Heap.get_other _ _ e]
  refine ⟨⟨t.loc,t.inj,strip,get,put⟩,t,fix,?_,off,rfl,?_,?_⟩
  · have emp : t.heap Heap.emp = f := by
      rw [place _ (by intro p u i; cases i),Heap.emp_join]
    apply Heap.ext
    intro p
    change (if f.get p = none then (t.heap Heap.emp).get p else none) = none
    rw [emp]
    split <;> first | assumption | rfl
  · intro h p
    by_cases u : f.get p = none
    · exact .inr u
    exact .inl (ite_eq_right u)
  · intro h
    apply Heap.ext
    intro p
    change (t.heap h).get p =
      (if f.get p = none then (t.heap h).get p else none).or (f.get p)
    cases e : f.get p with
    | none => cases (t.heap h).get p <;> rfl
    | some v => exact keep _ _ _ e

/-- Reserve an address for the caller without adding any cell.
The key left out of the image can itself occur in the old data. -/
theorem Embedding.omit_key {xs : List Loc} (free : d ∉ xs) :
    ∃ s : Embedding Loc, (∀ x ∈ xs, s.loc x = x) ∧
      (∀ y, s.loc y ≠ d) ∧ s.heap Heap.emp = Heap.emp := by
  obtain ⟨s,_,fix,empty,off,_⟩ := Embedding.reserve (xs := xs) (Heap.cell d .unit)
    (fun p m => Heap.get_other _ _ (fun e => free (e ▸ m)))
  refine ⟨s,fix,?_,empty⟩
  intro y e
  have u := off y
  rw [e,Heap.get_cell] at u
  contradiction

omit [InfiniteLoc Loc] in
private theorem moved_data {f : Loc → Loc} (away : ∀ p, f p ≠ d) (v : Value Loc) :
    ∃ ys : List Loc, d ∉ ys ∧ ∀ j : Loc → Loc, (∀ x ∈ ys, j x = x) →
      (v.mapLoc f).mapLoc j = v.mapLoc f := by
  induction v with
  | loc p =>
    exact ⟨[f p],by simp [(away p).symm],fun j fix => by simp [fix _ (by simp : f p ∈ [f p])]⟩
  | pair a b left right =>
    obtain ⟨u,m,p⟩ := left
    obtain ⟨v,n,t⟩ := right
    refine ⟨u ++ v,by simp [m,n],?_⟩
    intro j fix
    simp only [Value.mapLoc,p j fun x i => fix x (List.mem_append.mpr (.inl i)),
      t j fun x i => fix x (List.mem_append.mpr (.inr i))]
  | _ => exact ⟨[],by simp,fun _ _ => rfl⟩

/-- Fix the ports once. Every moved heap admits a finite bound
missing the root, including locations stored in nested pairs. -/
theorem Embedding.fresh_input {s : Embedding Loc} {xs : List Loc}
    (empty : s.heap Heap.emp = Heap.emp) (away : ∀ p, s.loc p ≠ d)
    (free : d ∉ xs) (h : Heap Loc) :
    ∃ ys, (∀ p ∈ xs, p ∈ ys) ∧ d ∉ ys ∧ within ys (s.heap h) := by
  obtain ⟨ks,k⟩ := h.finite
  induction ks generalizing h with
  | nil =>
    have e : h = Heap.emp := Heap.ext fun p => k p (by simp)
    rw [e,empty]
    exact ⟨xs,fun _ => id,free,by intro _ _ bad; cases bad⟩
  | cons p ps ih =>
    have rest : ∀ x, x ∉ ps → (h.put p none).get x = none := by
      intro x m
      by_cases e : x = p
      · subst x; simp
      rw [Heap.get_other _ _ e]
      exact k x (by simp [e,m])
    obtain ⟨us,large,off,bound⟩ := ih _ rest
    cases w : h.get p with
    | none => rw [Heap.put_same w] at bound; exact ⟨us,large,off,bound⟩
    | some v =>
      obtain ⟨vs,clear,keep⟩ := moved_data away v
      let ys := s.loc p :: (us ++ vs)
      have inside (x) (i : x ∈ us) : x ∈ ys :=
        List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl i)))
      refine ⟨ys,fun x i => inside _ (large x i),by simp [ys,(away p).symm,off,clear],?_⟩
      intro x u value
      by_cases e : x = s.loc p
      · subst x
        rw [s.get,w,Option.map_some] at value
        cases Option.some.inj value
        exact ⟨by simp [ys],fun j fix => keep j fun y i =>
          fix y (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr i))))⟩
      rw [s.put] at bound
      obtain ⟨i,ok⟩ := bound x u (by rwa [Heap.get_other _ _ e])
      exact ⟨inside x i,fun j fix => ok j fun y m => fix y (inside y m)⟩

/-- Derive a contract from tests with a private root. Inputs have
to permit this relabelling and the desired conclusion has to reflect
along it. No decomposition of the input group is used. -/
theorem Source.test_away {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    {P Q : HCtx Loc} {xs : List Loc} (src : Source lib) (ι : Fin n → Loc)
    (ports : ∀ i, ι i ∈ xs) (free : d ∉ xs)
    (move : ∀ s : Embedding Loc, s.heap Heap.emp = Heap.emp →
      (∀ p ∈ xs, s.loc p = p) →
      (∀ u, P u → P (u.image s.heap)) ∧ (∀ u, Q (u.image s.heap) → Q u))
    (test : ∀ A, (A ⊢ᶜ P) → (A ⊢ᶜ Upper (Atom (fun h =>
      ∃ ys, (∀ x ∈ xs, x ∈ ys) ∧ d ∉ ys ∧ within ys h))) → Triple A (lib ι) Q) :
    Triple P (lib ι) Q := by
  obtain ⟨s,fix,away,empty⟩ := Embedding.omit_key free
  obtain ⟨enter,back⟩ := move s empty fix
  let A := Both P (Upper (Atom (fun h =>
    ∃ ys, (∀ x ∈ xs, x ∈ ys) ∧ d ∉ ys ∧ within ys h)))
  have wire : s.loc ∘ ι = ι := funext fun i => fix _ (ports i)
  apply src.pull (A := A) (B := Q) s ι _ back
  · rw [wire]
    exact test A (fun _ m => m.1) (fun _ m => m.2)
  intro r p
  refine ⟨enter _ p,upper_atom.mpr ?_⟩
  rintro _ ⟨h,_,rfl⟩
  exact Embedding.fresh_input empty away free h

end
end CSL.Cmd
