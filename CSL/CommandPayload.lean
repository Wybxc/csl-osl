import CSL.CommandIsolation

/-! A reachable chain has at most one end containing non-pointer data.
Every *initially occupied* cell changed by any source command on any
normal path must have been reachable on entry. A changing heap and
arbitrary allocation choices do not supply extra access to old cells. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {ι : Fin n → Loc}
  {p q r : Loc} {h g : Heap Loc} {c : (Fin n → Loc) → Cmd Loc}

theorem Reachable.from_port (m : Reachable ι h q) :
    ∃ i, Reachable (fun _ : Fin 1 => ι i) h q := by
  induction m with
  | port i => exact ⟨i,.port 0⟩
  | load _ u ih =>
    obtain ⟨i,x⟩ := ih
    exact ⟨i,x.load u⟩

private theorem first (m : Reachable (fun _ : Fin 1 => p) h q) :
    q = p ∨ ∃ t, h.get p = some (.loc t) ∧ Reachable (fun _ : Fin 1 => t) h q := by
  induction m with
  | port _ => exact .inl rfl
  | load _ edge ih =>
    rcases ih with rfl|⟨t,hit,path⟩
    · exact .inr ⟨_,edge,.port 0⟩
    · exact .inr ⟨t,hit,path.load edge⟩

/-- Two terminal cells reached from the same entry must coincide.
A terminal here can even be an absent address or a pair. -/
theorem Reachable.same_end (l : Reachable (fun _ : Fin 1 => p) h q)
    (rpath : Reachable (fun _ : Fin 1 => p) h r)
    (stop : ∀ x, h.get q ≠ some (.loc x)) (done : ∀ x, h.get r ≠ some (.loc x)) :
    q = r := by
  have follows : Reachable (fun _ : Fin 1 => q) h r := by
    clear stop
    induction l with
    | port _ => exact rpath
    | load _ edge ih =>
      rcases first ih with rfl|⟨i,u,m⟩
      · exact (done _ edge).elim
      · rw [edge] at u
        cases Value.loc.inj (Option.some.inj u)
        exact m
  exact ((first follows).resolve_right (by rintro ⟨t,u,_⟩; exact stop t u)).symm

/-- The allocation policy may depend on the isolated cell. It still
cannot authorize overwriting it while it is occupied. -/
theorem Source.preserve_unreachable (src : Source c) {v : Value Loc}
    (old : h.get p = some v) (away : ¬ Reachable ι h p)
    {a : Allocator Loc} (out : c ι h a (some g)) : g.get p = some v := by
  let k := h.put p none
  let f := Heap.cell p v
  have gone : k.get p = none := Heap.get_put ..
  have d : k.disj f := ((Heap.emp_disj k).put gone (some v)).symm
  have whole : k.join f = h := by
    rw [Heap.join_comm d]
    change (Heap.emp.put p (some v)).join k = _
    rw [← Heap.put_join gone,Heap.emp_join]
    exact (Heap.put_put ..).trans (Heap.put_same old)
  have closed (q) (u : Reachable ι k q) : f.get q = none := by
    have ne : q ≠ p := fun e => away (e ▸ u.put (by simp))
    exact Heap.get_other _ _ ne
  have split := src.frame_all a d closed
  rw [← whole,split.2] at out
  change (c ι k (a.down f) >>= fun y => pure (y.join f)) (some g) at out
  obtain ⟨y,m,e⟩ := (Outcome.normal ..).mp out
  have fresh := ((split.1 y m).1 p).resolve_right (by simp [f])
  cases Option.some.inj e
  change (y.get p).or (f.get p) = _
  simp [fresh,f]

/-- Count distinct terminal cells of the *same initial heap*.
Each may change on its own successful execution and at its own policy.
In particular freeing a payload counts as a change. -/
theorem Source.payload_bound (src : Source c) (xs : List Loc) (distinct : xs.Nodup)
    (changed : ∀ p ∈ xs, ∃ v, h.get p = some v ∧ (∀ q, v ≠ .loc q) ∧
      ∃ a g, c ι h a (some g) ∧ g.get p ≠ some v) : xs.length ≤ n := by
  have one (i : Fin n) : ∃ t, ∀ q, Reachable (fun _ : Fin 1 => ι i) h q →
      (∀ r, h.get q ≠ some (.loc r)) → q = t := by
    by_cases hit : ∃ p, Reachable (fun _ : Fin 1 => ι i) h p ∧ ∀ r, h.get p ≠ some (.loc r)
    · obtain ⟨p,u,m⟩ := hit
      exact ⟨p,fun _ t s => t.same_end u s m⟩
    · exact ⟨ι i,fun q u t => (hit ⟨q,u,t⟩).elim⟩
  obtain ⟨f,entry⟩ := Classical.axiomOfChoice one
  have sub : xs ⊆ List.ofFn f := by
    intro q mem
    obtain ⟨v,hit,stop,a,g,out,diff⟩ := changed q mem
    have path : Reachable ι h q := Classical.byContradiction fun miss =>
      diff (src.preserve_unreachable hit miss out)
    obtain ⟨i,t⟩ := path.from_port
    exact List.mem_ofFn.mpr ⟨i,(entry i q t (fun p e =>
      stop p (Option.some.inj (hit.symm.trans e)))).symm⟩
  simpa using distinct.length_le_of_subset sub

end
end CSL.Cmd
