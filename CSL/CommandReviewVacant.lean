import CSL.CommandReviewReserved

/-! The two local tests cease to be necessary when an extra declared
port names the caller's status cell. Individual comparisons with a
single freshly allocated pointer suffice. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}

private theorem two_cells (qr : q ≠ r) (v w : Value Loc) :
    let h := (Heap.cell q v).join (Heap.cell r w)
    hsep (pt (.loc q) v) (pt (.loc r) w) h ∧
      Atom (hsep (pt (.loc q) v) (pt (.loc r) w)) (Group.one h) := by
  intro h
  have m : hsep (pt (.loc q) v) (pt (.loc r) w) h :=
    ⟨_,_,cell_disjoint qr _ _,rfl,by simp,by simp⟩
  exact ⟨m,upper_unique (cell_unique _ _ (pt_unique _ _))
    (upper_atom.mpr (by rintro _ rfl; exact m))⟩

/-- The positive request now takes the bypass. Even though the
client has a common receipt, the standalone positive test fails. -/
theorem bypass_no_local (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    ¬ Triple (Atom (hsep (pt x (.int 1)) (pt y (.int k)))) (review x ;; bypass x y z)
      (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) := by
  intro x y z test
  let a := prefer (fun _ : Heap Loc => t)
  let h := (Heap.cell q (.int 1)).join (Heap.cell r (.int k))
  have input := (two_cells qr (.int 1) (.int k)).2
  obtain ⟨_,obs,ok⟩ := test.test a h input
  obtain ⟨g,j,d⟩ := decision_present ok false
  obtain ⟨l,u,run⟩ := seq_normal.mp ((obs.mem g).mpr j)
  obtain ⟨_,seen,yes⟩ := (review_positive x y k).test a h input
  have f := (yes l).mp ((seen.mem l).mp u)
  have bit : l.get q = some (.bool true) := load_cell f
  have empty : l.get t = none := by
    obtain ⟨_,_,_,rfl,⟨p,i,rfl⟩,⟨b,m,rfl⟩⟩ := f
    cases Value.loc.inj i
    cases Value.loc.inj m
    exact (Heap.join_none ..).mpr ⟨Heap.get_other _ _ qt.symm,Heap.get_other _ _ rt.symm⟩
  rw [bypass,show a = prefer (fun _ => t) from rfl,onMatch_vacant bit empty] at run
  change some g = some l at run
  cases Option.some.inj run
  have conflict : g.get q = some (.bool false) := load_cell d
  cases Option.some.inj (bit.symm.trans conflict)

/-- A lone zero-score request may now complete. The status bit is
false and there is no approval under this same policy. -/
theorem delay_no_local (qr : q ≠ r) (qt : q ≠ t) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let F := fun h => ∃ v, decision x y k v h
    ¬ Triple (Upper (reviews x y k)) (either (review x ;; delay x y z) Cmd.skip)
      (Cond F (Atom F)) := by
  intro x y z F test
  let a := prefer (fun _ : Heap Loc => t)
  let h := Heap.cell q (.int 0)
  let g := Heap.cell q (.bool false)
  let s := Group.one (Heap.cell q .unit)
  let f := Group.one ((Heap.cell q (.int 1)).join (Heap.cell r (.int k)))
  have pre : Upper (reviews x y k) (Group.one h) :=
    ⟨s.union (f.union (Group.one h)),fun _ i => .inr (.inr i),
      plus_iff.mpr ⟨_,_,rfl,by simp only [x,pt_loc,atom_one,s],
        plus_iff.mpr ⟨_,_,rfl,(two_cells qr (.int 1) (.int k)).2,
          by simp only [x,pt_loc,atom_one,h]⟩⟩⟩
  obtain ⟨u,out,post⟩ := test.test a h pre
  obtain ⟨_,res,flag⟩ := (review_decline x).test a h (by simp only [x,pt_loc,atom_one,h])
  have no (j) : review x h a (some j) ↔ j = g := by
    rw [res.mem,flag]
    simp [x,g]
  have bit : g.get q = some (.bool false) := Heap.get_cell ..
  have eq : delay x y z g a = Cmd.skip g a := by
    rw [delay,branch,show load (val x) g = some (.bool false) from bit]
    exact onMatch_vacant bit (Heap.get_other _ _ qt.symm) _ _
  have outputs (j) : u.has j ↔ j = g ∨ j = h := by
    rw [← out.mem,either_eval,seq_normal]
    simp only [no,exists_eq_left,eq]
    change (some j = some g ∨ some j = some h) ↔ _
    simp
  have slice : Atom F (Group.one g) := by
    apply post
    intro j
    rw [outputs]
    constructor
    · rintro rfl
      exact ⟨.inl rfl,false,by simp [decision,x,g,hsep_emp]⟩
    · rintro ⟨e|rfl,v,d⟩
      · exact e
      have bad : h.get q = some (.bool v) := load_cell d
      simp [h] at bad
  have bad := (slice _).mpr ⟨true,(two_cells qr (.bool true) (.int k)).1⟩
  change (Heap.cell q (.bool true)).join (Heap.cell r (.int k)) = g at bad
  have yes : ((Heap.cell q (.bool true)).join (Heap.cell r (.int k))).get q =
      some (.bool true) := Heap.join_owned (Heap.get_cell ..)
  rw [bad,bit] at yes
  cases Option.some.inj yes

end
end CSL.Cmd.Settlement
