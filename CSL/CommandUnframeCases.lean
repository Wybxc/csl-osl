import CSL.CommandUnframe
import CSL.CommandReuse
import CSL.CommandLoops
import CSL.CommandPortContracts

/-! Why a fixed caller cannot in general be removed. Each example
uses only public operations. The first two change one slot into a
Boolean and release all temporary storage. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {p b : Loc}

private theorem reuse_beside (p b : Loc) :
    let x := Value.loc p
    let y := Value.loc b
    Triple (Resource (pt y .unit) (Upper (Atom (pt x y)))) (reuseTest x)
      (Resource (pt y .unit) (Upper (Atom (pt x (.bool false))))) := by
  intro x y
  rw [resource_upper_atom,resource_upper_atom]
  have locked : Triple (Atom (hsep (pt x y) (pt y .unit))) (reuseTest x)
      (Atom (hsep (pt x (.bool false)) (pt y .unit))) := by
    apply (reuse_false_iff ..).mpr
    intro h t
    apply (wand_pt_false ..).mpr
    intro q e
    rw [e,hsep_comm] at t
    have g : h.get q = some .unit := load_cell t
    simp [g]
  exact (locked.strengthen (upper_unique (cell_unique _ _ (pt_unique _ _)))).weaken
    (fun r t => ⟨r,Group.incl_refl r,t⟩)

private theorem reuse_match (ne : p ≠ b) :
    reuseTest (.loc p) (Heap.cell p (.loc b)) .allFree (some (Heap.cell p (.bool true))) := by
  apply (reuse_eval (Heap.get_cell ..) ..).mpr
  exact ⟨b,Heap.get_other _ _ ne.symm,by simp [Heap.cell]⟩

private theorem wrong_bit {c : Cmd Loc} {v : Value Loc}
    (yes : c (Heap.cell p v) .allFree (some (Heap.cell p (.bool true)))) :
    ¬ Triple (Upper (Atom (pt (.loc p) v))) c (Upper (Atom (pt (.loc p) (.bool false)))) := by
  intro t
  have pre : Upper (Atom (pt (.loc p) v)) (Group.one (Heap.cell p v)) :=
    upper_atom.mpr (by rintro _ rfl; simp)
  obtain ⟨s,o,m⟩ := t.test .allFree _ pre
  have diff := load_one (upper_atom.mp m ((o.mem _).mp yes))
  simp [load,val] at diff

/-- A dangling pointer in a value matters even with a one-port source. -/
theorem dangling_unframe (ne : p ≠ b) :
    let x := Value.loc p
    let y := Value.loc b
    let P := Upper (Atom (pt x y))
    let Q := Upper (Atom (pt x (.bool false)))
    Triple (Resource (pt y .unit) P) (reuseTest x) (Resource (pt y .unit) Q) ∧
      ¬ Triple P (reuseTest x) Q :=
  ⟨reuse_beside p b,wrong_bit (reuse_match ne)⟩

/-- Moving the very same pointer from the input to a second declared
port breaks removal even with address-free payloads at both ends. -/
theorem port_unframe (ne : p ≠ b) :
    let code := fun ι : Fin 2 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      [cmd| *x := y] ;; reuseTest x
    let c := code (fun i => if i = 0 then p else b)
    let P := Upper (Atom (pt (.loc p) .unit))
    let Q := Upper (Atom (pt (.loc p) (.bool false)))
    let F := pt (.loc b) .unit
    Source code ∧ Triple (Resource F P) c (Resource F Q) ∧ ¬ Triple P c Q := by
  intro code c P Q F
  let x := Value.loc p
  let y := Value.loc b
  refine ⟨?_,?_,?_⟩
  · unfold code reuseTest
    cmd_source
  · have put := assign_upper x .unit y F (d := val x) (e := val y) (fun _ _ => ⟨rfl,rfl⟩)
    have next := reuse_beside p b
    dsimp only at next
    rw [resource_upper_atom] at next
    unfold P
    rw [resource_upper_atom]
    exact put.bind next
  · apply wrong_bit (p := p) (v := .unit) (c := store (val x) (val y) ;; reuseTest x)
    have set (z) : store (val x) (val y) (Heap.cell p .unit) .allFree z ↔
        z = some (Heap.cell p y) := by simp [store,slot,x,val,Heap.cell]
    exact (seq_single _ set _).mpr (reuse_match ne)

/-- One and the same identity must be missing from the entire group. -/
def missingName (p : Loc) : HCtx Loc := fun s => ∃ j : Loc, j ≠ p ∧
  Upper (Atom (fun h => ∃ y : Loc, y ≠ j ∧ pt (.loc p) (.loc y) h)) s

theorem missingName_permute (p : Loc) (s : Permutation Loc) (r : Group (Heap Loc)) :
    missingName p r ↔ missingName (s.loc p) (r.image s.heap) := by
  have move (j : Loc) :
      Upper (Atom (fun h => ∃ y : Loc, y ≠ j ∧ pt (.loc p) (.loc y) h)) r ↔
      Upper (Atom (fun h => ∃ y : Loc, y ≠ s.loc j ∧ pt (.loc (s.loc p)) (.loc y) h))
        (r.image s.heap) := by
    apply s.upper_iff
    intro h
    constructor
    · rintro ⟨y,u,m⟩
      exact ⟨s.loc y,fun e => u (s.embedding.inj e),(s.pt_iff _ _ _).mp m⟩
    · rintro ⟨y,u,m⟩
      obtain ⟨x,rfl⟩ : ∃ x, y = s.loc x := ⟨_,(s.loc_back y).symm⟩
      exact ⟨x,fun e => u (congrArg _ e),(s.pt_iff (.loc p) (.loc x) h).mpr m⟩
  constructor
  · rintro ⟨j,u,m⟩
    exact ⟨s.loc j,fun e => u (s.embedding.inj e),(move j).mp m⟩
  · rintro ⟨y,u,m⟩
    obtain ⟨j,rfl⟩ : ∃ j, y = s.loc j := ⟨_,(s.loc_back y).symm⟩
    exact ⟨j,fun e => u (congrArg _ e),(move j).mpr m⟩

/-- No external address occurs in this group-level test. It asks
whether some identity other than the slot is absent from every
answer. A protected cell supplies such a witness. In isolation the
all-free policy can return every candidate, after freeing it. -/
theorem missing_name_unframe (ne : p ≠ b) :
    let x := Value.loc p
    let F := pt (.loc b) .unit
    let P := Upper (Atom (pt x .unit))
    let Q := missingName p
    Triple (Resource F P) (probe x) (Resource F Q) ∧ ¬ Triple P (probe x) Q := by
  intro x F P Q
  constructor
  · let A : HProp Loc := fun h => ∃ y : Loc, y ≠ b ∧ pt x (.loc y) h
    have ok : Triple (Resource F P) (probe x) (Resource F (Upper (Atom A))) := by
      unfold P
      rw [resource_upper_atom,resource_upper_atom]
      apply each
      intro h m a
      have old : h.get p = some .unit := load_cell m
      have busy : h.get b = some .unit := by
        rw [hsep_comm] at m
        exact load_cell m
      obtain ⟨y,t⟩ := a.ready h
      refine ⟨?_,⟨_,(probe_eval old _ _).mpr ⟨y,t,rfl⟩⟩,?_⟩
      · simp [x,probe_eval old]
      intro g z
      obtain ⟨w,u,e⟩ := (probe_eval old _ _).mp z
      have diff : w ≠ b := by rintro rfl; simpa [busy] using a.clear u
      obtain ⟨f,j,k,rfl⟩ := (cell_split p).mp m
      cases Option.some.inj e
      rw [Heap.put_put]
      exact ⟨Heap.cell p (.loc w),f,(Heap.emp_disj _).put j _,
        by simpa [Heap.cell] using Heap.put_join (h := Heap.emp) j (some (.loc w)),
        ⟨w,diff,p,rfl,rfl⟩,k⟩
    apply ok.weaken
    rintro s ⟨u,t,l,r⟩
    exact ⟨u,⟨b,ne.symm,t⟩,l,r⟩
  · intro t
    have pre : P (Group.one (Heap.cell p .unit)) :=
      upper_atom.mpr (by rintro _ rfl; simp [x])
    obtain ⟨s,out,j,diff,m⟩ := t.test .allFree _ pre
    have reach : s.has (Heap.cell p (.loc j)) :=
      (out.mem _).mp ((probe_cell ..).mpr ⟨j,Heap.get_other _ _ diff,rfl⟩)
    obtain ⟨y,u,k⟩ := upper_atom.mp m reach
    have e := load_one k
    simp [load,val] at e
    exact u e.symm

/-- With a completely unconstrained frame a leak can be attributed to
the frame, even though the input and the intended result are identical. -/
theorem leak_unframe (p : Loc) :
    let code := fun ι : Fin 1 → Loc =>
      let x := Value.loc (ι 0)
      [cmd| *x := alloc(#()) ;; *x := #()]
    let c := code (fun _ => p)
    let P := Upper (Atom (pt (.loc p) .unit))
    let F : HProp Loc := fun _ => True
    Source code ∧ Triple (Resource F P) c (Resource F P) ∧ ¬ Triple P c P := by
  intro code c P F
  let x := Value.loc p
  refine ⟨?_,?_,?_⟩
  · unfold code
    cmd_source
  · unfold P
    rw [resource_upper_atom]
    apply (allocate x .unit .unit F (e := val .unit) (by intros; rfl)).bind
    apply upper_exists
    intro w
    apply (assign_upper x w .unit (hsep (pt w .unit) F) (d := val x)
      (e := val .unit) (fun _ _ => ⟨rfl,rfl⟩)).weaken
    intro s t
    apply upper_atom.mpr
    intro g m
    obtain ⟨u,v,d,rfl,k,_⟩ := upper_atom.mp t m
    exact ⟨u,v,d,rfl,k,trivial⟩
  · intro t
    let h := Heap.cell p (.unit : Value Loc)
    have pre : P (Group.one h) := upper_atom.mpr (by rintro _ rfl; simp [h])
    obtain ⟨s,out,m⟩ := t.test .allFree _ pre
    obtain ⟨y,j⟩ := h.fresh
    have ne : y ≠ p := by rintro rfl; simp [h] at j
    let g := h.put y (some .unit)
    have run : c h .allFree (some (g.put p (some .unit))) := by
      apply seq_normal.mpr
      refine ⟨g.put p (some (.loc y)),?_,?_⟩
      · change alloc (val x) (val .unit) h .allFree _
        rw [alloc,slot_val p (Heap.get_cell ..)]
        exact ⟨y,j,rfl⟩
      · change store (val x) (val .unit) _ _ _
        simp [store,slot,val,x]
    have answer := upper_atom.mp m ((out.mem _).mp run)
    rw [pt_loc] at answer
    have bad := congrArg (fun a => Heap.get a y) answer
    simp [g,Heap.cell,Heap.get_other _ _ ne] at bad

end
end CSL.Cmd
