import CSL.CommandResourceFrame
import CSL.CommandLoops

/-! Whole-group progress is insufficient for updating the left
resource. Both local states and both caller states really occur. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q d : Loc}

/-- The true flag and its caller wait forever. The other caller
finishes, so this is a loss of a witness with a productive group. -/
theorem wait_loses_caller (ne : q ≠ d) :
    let x := Value.loc q
    let y := Value.loc d
    let F := fun h => ∃ b, pt x (.bool b) h
    let W := fun h => ∃ b, pt y (.bool b) h
    let G := pt x (.bool false)
    let wait := [cmd| while: *x do skip]
    Triple (Atom F) wait (Atom G) ∧
    ∃ s, Resource F (Atom W) s ∧ Resource W (Atom F) s ∧
      Triple (Atom s.has) wait (Atom (hsep G (pt y (.bool false)))) ∧
      ¬ Triple (Atom s.has) wait (Resource G (Atom W)) := by
  intro x y F W G wait
  constructor
  · apply (wait_mixed x).strengthen
    intro s m
    apply plus_iff.mpr
    refine ⟨Group.one (Heap.cell q (.bool true)),Group.one (Heap.cell q (.bool false)),
      Group.ext ?_,by simp [x,atom_one],by simp [x,atom_one]⟩
    intro h
    rw [m]
    change (∃ b, pt (.loc q) (.bool b) h) ↔ h = _ ∨ h = _
    simp only [pt_loc]
    constructor
    · rintro ⟨(_|_),v⟩
      · exact .inr v
      · exact .inl v
    · rintro (v|v)
      · exact ⟨true,v⟩
      · exact ⟨false,v⟩
  let row (b : Bool) := (Heap.cell q (.bool b)).join (Heap.cell d (.bool b))
  let s := (Group.one (row true)).union (Group.one (row false))
  have present (b : Bool) : s.has (row b) := by
    cases b
    · exact .inr rfl
    · exact .inl rfl
  have both (b : Bool) : hsep (pt x (.bool b)) (pt y (.bool b)) (row b) :=
    ⟨_,_,cell_disjoint ne _ _,rfl,by simp [x],by simp [y]⟩
  have first : Resource F (Atom W) s := by
    refine ⟨⟨W,Heap.cell d (.bool false),false,by simp [y]⟩,fun _ => Iff.rfl,?_,?_⟩
    · have part b : hsep W F (row b) := by
        rw [hsep_comm]
        obtain ⟨l,f,cut,e,i,j⟩ := both b
        exact ⟨l,f,cut,e,⟨b,i⟩,b,j⟩
      rintro _ (rfl|rfl) <;> apply part
    · rintro h ⟨b,v⟩
      rw [pt_loc] at v
      subst h
      refine ⟨_,cell_disjoint ne.symm _ (.bool b),⟨b,by simp [x]⟩,?_⟩
      rw [Heap.join_comm (cell_disjoint ne.symm _ _)]
      exact present b
  have other : Resource W (Atom F) s := by
    refine ⟨⟨F,Heap.cell q (.bool false),false,by simp [x]⟩,fun _ => Iff.rfl,?_,?_⟩
    · have part b : hsep F W (row b) := by
        obtain ⟨l,f,cut,e,i,j⟩ := both b
        exact ⟨l,f,cut,e,⟨b,i⟩,b,j⟩
      rintro _ (rfl|rfl) <;> apply part
    · rintro h ⟨b,v⟩
      rw [pt_loc] at v
      subst h
      exact ⟨_,cell_disjoint ne _ (.bool b),⟨b,by simp [y]⟩,present b⟩
  have finish : Triple (Atom s.has) wait (Atom (hsep G (pt y (.bool false)))) := by
    let A (b : Bool) := Atom (hsep (pt x (.bool b)) (pt y (.bool b)))
    have test (b) : A b ⊢ᶜ Upper (Atom (fun h => load (val x) h = some (.bool b))) :=
      fun _ m => upper_atom.mpr fun h i => load_cell ((m h).mp i)
    have one (b) : A b (Group.one (row b)) := by
      intro h
      exact ⟨by rintro rfl; exact both b,fun v => cell_unique _ _ (pt_unique _ _) v (both b)⟩
    apply (loop_invariant_sum (test true) (skip_spec _) (loop_done (test false) _)).strengthen
    intro u m
    exact plus_iff.mpr ⟨_,_,Group.ext m,one true,one false⟩
  refine ⟨s,first,other,finish,?_⟩
  intro bad
  obtain ⟨u,_,shape,l,all,_,give⟩ := (finish.both bad).run (spread_sees s) (fun _ => Iff.rfl)
  have m : l.has (Heap.cell d (.bool true)) := (all _).mpr ⟨true,by simp [y]⟩
  obtain ⟨_,cut,_,i⟩ := give _ m
  have z := (shape _).mp i
  rw [hsep_comm] at z
  have read : (Heap.join _ _).get d = some (.bool false) := load_cell z
  rw [Heap.join_owned (Heap.get_cell ..)] at read
  cases Option.some.inj read

end
end CSL.Cmd
