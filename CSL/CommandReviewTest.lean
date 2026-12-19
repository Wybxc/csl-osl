import CSL.CommandReviewIncidence
import CSL.CommandOptional

/-! Test the exact contract required for independent publication
using a second ordinary triple. No policy occurs in its statement.
When the request format differs from the decision format, skip
already supplies the extra branch. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {s : Group (Heap Loc)} {P : HCtx Loc} {c d : Cmd Loc}

theorem issue_test_iff (qt : q ≠ t)
    (all : Triple P c (Resource (pt (.loc t) .unit)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))))
    (other : Triple (Upper P) d (Upper (Atom (fun h =>
      ¬ ∃ v, hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) h)))) :
    let F := fun h => ∃ v, hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) h
    Triple P (c ;; (stamp (.loc q) (.loc r) ;; publish (.loc q) (.loc t)))
        (issued (.loc q) (.loc t)) ↔
      Triple (Upper P) (either c d) (Cond F (Atom F)) := by
  intro F
  have bound : Triple P c (Upper (Atom F)) :=
    all.weaken (fun _ m => upper_atom.mpr (fun _ i => framed_decision m i))
  rw [issued_iff qt all,optional_atom bound other]
  constructor
  · rintro both u p h i a g run y ⟨v,m⟩
    obtain ⟨z,o,b⟩ := both u p h i a g run v
    rw [hsep_comm] at b m
    have eq := cell_unique _ _ (fun _ _ l k => decision_one l k) b m
    exact eq ▸ o
  · intro exactOut u p h i a g run v
    obtain ⟨_,_,ok⟩ := all.run (spread_sees u) p
    obtain ⟨y,_,m⟩ := framed_present ok v
    exact ⟨y,exactOut u p h i a g run y ⟨v,m⟩,m⟩

theorem review_disjoint (m : reviews (.loc q) (.loc r) k s) {h : Heap Loc}
    (i : s.has h) (v : Bool) : h.get q ≠ some (.bool v) := by
  obtain ⟨_,_,rfl,a,u⟩ := plus_iff.mp m
  obtain ⟨_,_,rfl,y,n⟩ := plus_iff.mp u
  rcases i with l|l|l
  · have t := (a h).mp l
    rw [pt_loc] at t
    simp [t]
  · have t : h.get q = some (.int 1) := load_cell ((y h).mp l)
    simp [t]
  · have t := (n h).mp l
    rw [pt_loc] at t
    simp [t]

/-- No auxiliary cell, write or extra operation in the actual client.
The probe includes every nonempty part of a legal input group. -/
theorem review_issue_iff (qt : q ≠ t) (made : Program c)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let B := Resource (pt z .unit) (reviews x y k)
    let F := fun h => ∃ v, hsep (decision x y k v) (pt z .unit) h
    Triple B (c ;; (stamp x y ;; publish x z)) (issued x z) ↔
      Triple (Upper B) (either c Cmd.skip) (Cond F (Atom F)) := by
  intro x y z B F
  apply issue_test_iff qt (frame all made _)
  apply (skip_spec _).weaken
  rintro _ ⟨s,sub,u,p,split,_⟩
  apply upper_atom.mpr
  rintro h i ⟨v,l,f,_,eq,w,_⟩
  obtain ⟨g,j,_,e,g₀,j₀⟩ := split h (sub i)
  have a : h.get q = some (.bool v) := eq.symm ▸ Heap.join_owned (load_cell w)
  have b : g.get q = some (.bool v) := by
    rw [e] at a
    rw [pt_loc] at j₀
    subst j
    change (g.get q).or ((Heap.cell t .unit).get q) = _ at a
    simpa [Heap.cell,Heap.get_other _ _ qt] using a
  exact review_disjoint p g₀ v b

end
end CSL.Cmd.Settlement
