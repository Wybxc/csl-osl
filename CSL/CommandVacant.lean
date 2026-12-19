import CSL.CommandLocal

/-! A declared address which is absent and never offered cannot
supply an extra working cell, even on just one normal path. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q : Loc} {a : Allocator Loc}
  {h g : Heap Loc} {c : Cmd Loc}

private theorem apart_slot {d : Expr Loc} {p : Loc} (absent : h.get q = none)
    (used : slot d h = some p) : q ≠ p := by
  rintro rfl
  cases t : d h with
  | none => simp [slot,t] at used
  | some x =>
    cases x with
    | loc r =>
      by_cases e : r = q
      · simp [slot,t,e,absent] at used
      · cases val : h.get r <;> simp [slot,t,val,e] at used
    | _ => simp [slot,t] at used

theorem Program.unoffered (made : Program c) (avoid : ∀ x, ¬ a.offers x q)
    (empty : h.get q = none) (run : c h a (some g)) : g.get q = none := by
  have split {test : Expr Loc} {j k : Cmd Loc}
      (yes : ∀ {h g : Heap Loc}, h.get q = none → j h a (some g) → g.get q = none)
      (no : ∀ {h g : Heap Loc}, h.get q = none → k h a (some g) → g.get q = none)
      {h g : Heap Loc} (m : h.get q = none) (u : Cmd.branch test j k h a (some g)) : g.get q = none := by
    unfold Cmd.branch at u
    cases v : test h with
    | none => simp [v] at u
    | some x =>
      cases x with
      | bool flag =>
        cases flag
        · exact no m (by simpa [v] using u)
        · exact yes m (by simpa [v] using u)
      | _ => simp [v] at u
  induction made generalizing h g with
  | «skip» => cases Option.some.inj run; exact empty
  | diverge => contradiction
  | @store d e _ _ =>
    cases read : e h <;> cases use : slot d h <;> simp [Cmd.store,read,use] at run
    rwa [run,Heap.get_other _ _ (apart_slot empty use)]
  | @free d _ =>
    cases use : slot d h <;> simp [Cmd.free,use] at run
    rwa [run,Heap.get_other _ _ (apart_slot empty use)]
  | @alloc d e _ _ =>
    cases read : e h <;> cases use : slot d h <;> simp [Cmd.alloc,read,use] at run
    obtain ⟨b,m,eq⟩ := run
    have ne : q ≠ b := by rintro rfl; exact avoid _ m
    rwa [eq,Heap.get_other _ _ (apart_slot empty use),Heap.get_other _ _ ne]
  | seq _ _ left right =>
    obtain ⟨x,u,v⟩ := seq_normal.mp run
    exact right (left empty u) v
  | choice _ branches =>
    obtain ⟨j,x⟩ := run
    exact branches j empty x
  | branch _ _ _ yes no => exact split yes no empty run
  | loop _ _ body =>
    obtain ⟨j,go⟩ := run
    induction j generalizing h g with
    | zero => contradiction
    | succ j previous =>
      rw [approx] at go
      apply split _ _ empty go
      · intro h g m u
        obtain ⟨x,t,v⟩ := seq_normal.mp u
        exact previous (body m t) v
      · intro h g m v
        cases Option.some.inj v; exact m

/-- A counterpolicy can keep any fixed finite interface out of all
offers. Addresses already held in the heap are still accessible. -/
theorem avoid_ports {n : Nat} (ι : Fin n → Loc) :
    ∃ a : Allocator Loc, ∀ i h, ¬ a.offers h (ι i) := by
  let offers := fun h : Heap Loc => fun q => h.get q = none ∧ q ∉ List.ofFn ι
  have ready (h) : ∃ q, offers h q := by
    obtain ⟨xs,s⟩ := h.finite
    obtain ⟨q,t⟩ := InfiniteLoc.fresh (xs ++ List.ofFn ι)
    rw [List.mem_append,not_or] at t
    exact ⟨q,s _ t.1,t.2⟩
  exact ⟨⟨offers,ready,fun _ _ m => m.1⟩,fun i _ m => m.2 (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

end
end CSL.Cmd
