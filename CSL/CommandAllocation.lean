import CSL.CommandFrame
import CSL.CommandSyntax
import CSL.Witness

/-! An output slot, a common result, and the effect of a single
heap-dependent policy. All object code uses only pointer identity. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

theorem save (p w : Value Loc) :
    Triple (Atom (pt p w)) [cmd| *p := alloc(*p)]
      (Upper (Atom (fun h => ∃ v, hsep (pt p v) (pt v w) h))) := by
  have unit (G : HProp Loc) : hsep G emp = G := by
    funext h
    apply propext
    constructor
    · rintro ⟨l,g,_,rfl,m,e⟩
      change g = Heap.emp at e
      simpa [e] using m
    · exact fun m => ⟨h,Heap.emp,Heap.disj_emp _,(Heap.join_emp h).symm,m,rfl⟩
  have t := allocate (e := load (val p)) p w w emp (fun _ m => load_cell m)
  simp only [unit] at t
  exact t.strengthen (fun r m => ⟨r,Group.incl_refl _,m⟩)

/-- Even if the policy would offer the missing destination, the
instruction faults before any cell is created. -/
theorem missing_slot (p : Loc) (w : Value Loc) (h : Heap Loc) (missing : h.get p = none)
    (a : Allocator Loc) (z) :
    alloc (val (.loc p)) (val w) h a z ↔ z = none := by
  simp [alloc,slot,val,missing]

private theorem occupies {p b : Loc} {h g : Heap Loc}
    (m : alloc (val (.loc p)) (load (val (.loc p))) h
      (prefer (fun _ => b)) (some g)) : g.get b ≠ none := by
  cases u : h.get p with
  | none => simp [alloc,load,slot,val,u] at m
  | some w =>
    simp only [alloc,slot_val p u,show load (val (.loc p)) h = some w from u] at m
    obtain ⟨l,a,e⟩ := m
    cases Option.some.inj e
    by_cases d : b = p
    · subst b; simp
    rw [Heap.get_other _ _ d]
    by_cases v : b = l
    · subst b; simp
    rw [Heap.get_other _ _ v]
    intro clear
    exact v ((prefer_free (pick := fun _ => b) clear l).mp a).symm

/-- The policy prefers b whenever possible. Each exit owns b, either
from the allocation or from the frame. Any proposed product has an
empty-frame column whose heaps must all be disjoint from b. -/
theorem no_common {p b : Loc} (different : p ≠ b) (w : Value Loc) (Q : HCtx Loc) :
    let x := Value.loc p
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell b (.bool true)))
    ¬ Triple (Sep (Atom (pt x w)) (· = T)) [cmd| *x := alloc(*x)]
        (Lower (Sep Q (· = T))) := by
  intro x T t
  let h := Heap.cell p w
  let r : Group (Heap Loc) :=
    ⟨hsep (Group.one h).has T.has,
      h,h,Heap.emp,Heap.disj_emp _,(Heap.join_emp _).symm,rfl,.inl rfl⟩
  have input : Sep (Atom (pt x w)) (· = T) r := by
    refine ⟨Group.one h,T,?_,rfl,?_,fun _ => Iff.rfl⟩
    · simp only [x,pt_loc]
      exact fun _ => Iff.rfl
    · rintro _ rfl _ (rfl|rfl)
      · exact Heap.disj_emp _
      · exact cell_disjoint different _ _
  obtain ⟨s,e,d,l,u,v,_,rfl,cross,full⟩ :=
    t.run (fixed_sees (prefer fun _ => b) r) input
  obtain ⟨g,m⟩ := u.live
  have free := (cross g m (Heap.cell b (.bool true)) (.inr rfl) b).resolve_right (by simp)
  have out : s.has g := l ((full g).mpr
    ⟨g,Heap.emp,Heap.disj_emp _,(Heap.join_emp _).symm,m,.inl rfl⟩)
  obtain ⟨_,_,hit⟩ := (fixed_exit e _).mp out
  exact occupies hit free

end
end CSL.Cmd
