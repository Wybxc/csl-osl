import CSL.Simulation

/-! Positive evidence goes in the other direction as well. An individual
exit, even a fault, survives extension by heaps outside a finite set under
the allocator offering every fresh location. This does not preserve
absence or promise to reproduce the original policy. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc}
  {x : Row Loc} {a : Allocator Loc} {z : Option (Row Loc)}

private theorem access_lift (v : Value Loc) (op : Value Loc → Value Loc × Option (Value Loc))
    (h : access v op x a z) :
    ∃ ps : List Loc, ∀ f : Heap Loc, (∀ p ∈ ps, f.get p = none) →
      access v op (attach x f) .allFree (z.map (fun y => attach y f)) := by
  obtain ⟨i,g⟩ := x
  by_cases ok : ∃ p, v = .loc p
  · obtain ⟨p,rfl⟩ := ok
    refine ⟨[p],fun f free => ?_⟩
    have m := free p (by simp)
    cases k : g.get p with
    | none =>
      have e := (access_missing k ..).mp h
      apply (access_missing ((Heap.join_none g f p).mpr ⟨k,m⟩) ..).mpr
      rw [e]; rfl
    | some w =>
      have e := (access_hit k ..).mp h
      apply (access_hit (Heap.join_owned (f := f) k) ..).mpr
      simp [e,attach,Heap.put_join m]
  · have e := (access_invalid ok ..).mp h
    refine ⟨[],fun f _ => (access_invalid ok ..).mpr ?_⟩
    rw [e]; rfl

/-- The set may depend on the particular outcome. In particular a
failing read has to protect the absence of the missing cell. No safety
assumption is used. Apply with a disjoint heap for resource reasoning. -/
theorem Prog.lift_result (t : Prog c) (h : c x a z) :
    ∃ ps : List Loc, ∀ f : Heap Loc, (∀ p ∈ ps, f.get p = none) →
      c (attach x f) .allFree (z.map (fun y => attach y f)) := by
  induction t generalizing x z with
  | bottom => exact h.elim
  | ret e =>
    change z = some (e x.1,x.2) at h
    subst z; exact ⟨[],fun _ _ => rfl⟩
  | alloc w =>
    obtain ⟨p,pick,rfl⟩ := h
    refine ⟨[p],fun f clear => ?_⟩
    have m := clear p (by simp)
    refine ⟨p,(Heap.join_none ..).mpr ⟨a.clear pick,m⟩,?_⟩
    simp [attach,Heap.put_join m]
  | read p => exact access_lift p _ h
  | write p v => exact access_lift p _ h
  | free p => exact access_lift p _ h
  | input _ ih => exact ih x.1 h
  | choice _ ih =>
    obtain ⟨i,k⟩ := h
    obtain ⟨ps,l⟩ := ih i k
    exact ⟨ps,fun f e => ⟨i,l f e⟩⟩
  | @seq c k _ _ left right =>
    rcases (Outcome.bind_mem (c x a) (fun y => k y a) z).mp h with ⟨rfl,failed⟩|⟨y,first,g⟩
    · obtain ⟨ps,u⟩ := left failed
      exact ⟨ps,fun f e => seq_fault.mpr (.inl (u f e))⟩
    · obtain ⟨ps,u⟩ := left first
      obtain ⟨qs,v⟩ := right g
      refine ⟨ps ++ qs,fun f e => ?_⟩
      rw [CSL.seq,extend_apply,Outcome.bind_mem]
      exact .inr ⟨attach y f,u f (fun p m => e p (List.mem_append_left _ m)),
        v f (fun q m => e q (List.mem_append_right _ m))⟩

/-- One extra cell can always be chosen disjoint from the input,
the output and all the locations needed by an individual outcome. -/
theorem Prog.lift_cell (t : Prog c) (h : c x a z) :
    ∃ p : Loc, x.2.get p = none ∧ (∀ y, z = some y → y.2.get p = none) ∧
      ∀ w, c (attach x (Heap.cell p w)) .allFree (z.map (fun y => attach y (Heap.cell p w))) := by
  obtain ⟨ps,keep⟩ := t.lift_result h
  obtain ⟨xs,first⟩ := x.2.finite
  obtain ⟨ys,last⟩ := (z.getD x).2.finite
  obtain ⟨p,u⟩ := InfiniteLoc.fresh (xs ++ ys ++ ps)
  simp only [List.mem_append,not_or] at u
  refine ⟨p,first p u.1.1,?_,fun w => keep _ ?_⟩
  · intro y e; subst z
    exact last p u.1.2
  · intro q m
    exact Heap.get_other Heap.emp _ (by rintro rfl; exact u.2 m)

/-- Offering all free addresses gives the largest outcome at each
input. This applies to individual exits and to faults, not to arbitrary
postconditions on the whole result. -/
theorem Prog.allFree (t : Prog c) (h : c x a z) : c x .allFree z := by
  obtain ⟨_,keep⟩ := t.lift_result h
  have e := keep Heap.emp (fun _ _ => rfl)
  cases z <;> simpa [attach] using e

end
end CSL
