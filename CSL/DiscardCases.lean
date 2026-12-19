import CSL.Discard
import CSL.Opacity

/-! Quantifier checks for a discarded call. An exact family ranging
over every live address has no globally reserved location. A family
of fresh allocations has a hole in each row, but no common hole. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

theorem no_global_slot {r : Cap Loc} (h : Atom (fun p => pt p .unit) r) (p : Loc) :
    ∃ x, r.has x ∧ x.2.get p ≠ none :=
  ⟨(.loc p,Heap.cell p .unit),(h _).mpr ⟨p,rfl,rfl⟩,by simp⟩

/-- A batch releases the whole family of singleton resources.
The caller's address survives the ignored call only lexically. -/
theorem free_all_iff (k : Var → Expr Loc) :
    Triple (Atom fun p => pt p .unit)
        (fromInput (fun x => [heap| {invoke k unit} ;; Free x])) (UnitAtom emp) ↔
      Triple (UnitAtom emp) (fromInput k) (Upper (Atom fun _ => emp)) := by
  let e : Var → Expr Loc := fun x => [heap| Free x]
  have tail : Triple (Atom fun p => pt p .unit) (fromInput e) (UnitAtom emp) := by
    rw [unit_emp,← upper_atRow]
    refine (Triple.rows (p := fun p => pt p .unit) ?_).strengthen
      (fun r t => ⟨r,Group.incl_refl _,t⟩)
    rintro ⟨v,h⟩ ⟨q,eq,d⟩
    change v = .loc q at eq
    change h = Heap.cell q .unit at d
    subst v h
    have t := Triple.free (.loc q) .unit (.loc q)
    rw [atom_cell,unit_emp] at t
    change Triple _ _ (Upper (AtRow (.unit,Heap.emp)))
    rw [upper_atRow]
    apply t.congr
    intro u z x hx
    have eq : x = (.loc q,Heap.cell q .unit) := (z x).mp hx
    subst x
    change _ = (Raw.release (Raw.val (.loc q))).run _
    rw [Raw.free_val]
  change Triple _ (fromInput (fun x => thenDo (invoke k unit) (e x))) _ ↔ _
  rw [fromInput_then,split_discard k (fromInput_prog e) ?_,and_iff_left tail]
  obtain ⟨p,_⟩ := Heap.fresh (Heap.emp (Loc := Loc))
  refine ⟨⟨row (fun v => pt v .unit),⟨(.loc p,Heap.cell p .unit),p,rfl,rfl⟩⟩,
    fun _ => Iff.rfl,?_⟩
  intro s hs x _
  obtain ⟨q,free⟩ := x.2.fresh
  refine ⟨q,free,?_⟩
  intro y hy
  rw [unit_emp] at hs
  have eq : y = (.unit,.emp) := (hs y).mp hy
  subst y; rfl

/-- On a closed data input, the existence of a hole common to the
whole output is as strong as an empty heap. It need not be chosen
before the call. No constraint is imposed on returned values. -/
theorem common_hole_iff (k : Var → Expr Loc) {i : Value Loc}
    (fixed : ∀ s : Renaming Loc, s.act i = i) :
    Triple (AtRow (i,Heap.emp)) (fromInput k)
        (Alt fun p : Loc => Upper (Atom fun _ h => h.get p = none)) ↔
      Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom fun _ => emp)) := by
  constructor
  · intro t
    obtain ⟨s,u,p,post⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    have bound : BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun _ => emp) := by
      rw [(fromInput_prog k).bound_at]
      rintro (_|y) hit
      · exact (u.safe hit).elim
      refine ⟨y,rfl,Heap.ext ?_⟩
      intro q
      let a := swap q p
      have run := (fromInput_rename k a _ _ _).mp hit
      have eq : a.onRow (i,Heap.emp) = (i,Heap.emp) := by simp [Renaming.onRow,fixed]
      rw [eq,Option.map_some] at run
      have free := upper_atom.mp post ((u.mem _).mp ((fromInput_prog k).allFree run))
      change (a.heap y.2).get p = none at free
      rw [← show a.loc q = p from swap_left _ _,a.get] at free
      simpa using free
    apply bound.triple
    intro X r h pre
    obtain ⟨v,m,_⟩ := t.run h pre
    obtain ⟨y,hy⟩ := v.live
    exact ⟨y,(m.mem _).mpr hy⟩
  · intro t
    obtain ⟨p,_⟩ := Heap.fresh (Heap.emp (Loc := Loc))
    apply t.weaken
    intro s u
    refine ⟨p,upper_atom.mpr ?_⟩
    intro y h
    have eq : y.2 = Heap.emp := upper_atom.mp u h
    change y.2.get p = none
    rw [eq]; rfl

/-- Placing the existential inside the atom accepts a leaking call.
The counterexample retains the allocation only in the heap. -/
theorem per_row_hole :
    let c := fromInput (Loc := Loc) (fun _ => [heap| ref #() ;; #()])
    Triple (UnitAtom emp) c (Upper (Atom fun _ h => ∃ p, h.get p = none)) ∧
      ¬ Triple (UnitAtom emp) c (Alt fun p : Loc => Upper (Atom fun _ h => h.get p = none)) := by
  intro c
  have code : c = alloc .unit ;; constVal .unit := by
    funext x
    change (Raw.letIn (Raw.ref (Raw.val .unit)) fun _ => Raw.val .unit).run x = _
    rw [Raw.let_run,Raw.ref_val]; rfl
  rw [code,unit_emp]
  constructor
  · apply (Triple.alloc _ _).bind
    apply Triple.rows
    exact fun x _ => (Triple.const x _).eachOut (Heap.fresh x.2)
  · intro t
    obtain ⟨_,m,p,u⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    have run : (alloc .unit ;; constVal .unit) (.unit,Heap.emp) (.allFree (Loc := Loc))
        (some (.unit,Heap.cell p .unit)) :=
      seq_normal.mpr ⟨(.loc p,Heap.cell p .unit),⟨p,rfl,rfl⟩,rfl⟩
    have d : (Heap.cell p .unit).get p = none := upper_atom.mp u ((m.mem _).mp run)
    simp at d

end
end CSL.HeapLang
