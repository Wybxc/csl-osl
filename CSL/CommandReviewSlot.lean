import CSL.CommandReviewProducts

/-! The caller can keep its reservation in the library test. This
restores the converse even when a declared port aliases that slot. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {c : Cmd Loc} {h g : Heap Loc} {s : Group (Heap Loc)}

private theorem same_positive
    (i : hsep (hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k))) (pt (.loc t) .unit) h)
    (j : hsep (hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k))) (pt (.loc t) .unit) g) :
    h = g := by
  rw [hsep_comm] at i j
  exact cell_unique _ _ (cell_unique _ _ (pt_unique _ _)) i j

private theorem other_empty (qr : q ≠ r) (rt : r ≠ t)
    (p : Resource (pt (.loc t) .unit) (reviews (.loc q) (.loc r) k) s)
    (pos : hsep (hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k))) (pt (.loc t) .unit) h)
    (g : Heap Loc) (i : s.has g) (ne : g ≠ h) : g.get r = none := by
  obtain ⟨_,m,part,_⟩ := p
  obtain ⟨l,f,d,rfl,b,u⟩ := part g i
  obtain ⟨_,_,rfl,a,z⟩ := plus_iff.mp m
  obtain ⟨_,_,rfl,y,n⟩ := plus_iff.mp z
  rw [pt_loc] at u
  subst f
  refine (Heap.join_none ..).mpr ⟨?_,Heap.get_other _ _ rt⟩
  rcases b with j|j|j
  · have l0 := (a l).mp j
    rw [pt_loc] at l0
    rw [l0]; exact Heap.get_other _ _ qr.symm
  · exact False.elim (ne (same_positive ⟨_,_,d,rfl,(y l).mp j,by simp⟩ pos))
  · have l0 := (n l).mp j
    rw [pt_loc] at l0
    rw [l0]; exact Heap.get_other _ _ qr.symm

/-- In contrast to the standalone equivalence, this applies to any
constructed command, including a library explicitly wired to t. -/
theorem reserved_common_iff (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (made : Program c)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let T := pt z .unit
    let G := hsep (pt x (.int 1)) (pt y (.int k))
    Triple (Resource T (reviews x y k))
        (c ;; (stamp x y ;; publish x z)) (Lower (issued x z)) ↔
      Triple (Upper (Atom (hsep G T))) c
        (Resource T (Plus (Atom (decision x y k true)) (Atom (decision x y k false)))) := by
  intro x y z T G
  have check := frame all made T
  refine ⟨?_,issued_via qt check (fun _ p => reserved_positive p)⟩
  rintro client X ⟨u,obs,pre⟩
  obtain ⟨s,m⟩ := review_group qr qt rt k
  obtain ⟨h,i,pos⟩ := lower_upper_atom.mp (reserved_positive m)
  have sub : u ≤ s := by
    intro g j
    exact same_positive pos (upper_atom.mp pre j) ▸ i
  obtain ⟨a,atH⟩ : ∃ a, X a (some h) := by
    obtain ⟨g,j⟩ := u.live
    rw [same_positive pos (upper_atom.mp pre j)]
    exact origin obs j
  let D := fun v => hsep (decision x y k v) T
  have needs (g) (d : D true g) : g.get r ≠ none := by
    obtain ⟨l,f,_,rfl,yes,_⟩ := d
    simp only [decision,↓reduceIte] at yes
    rw [hsep_comm] at yes
    have read : (l.join f).get r = some (.int k) := Heap.join_owned (load_cell yes)
    exact fun j => by cases read.symm.trans j
  have joint := owner_outputs made ((Heap.cell q .unit).join (Heap.cell t .unit)) D needs
    (s := s) (fun Y v => by
      obtain ⟨_,out,d⟩ := check.run v m
      obtain ⟨_,last,_,common⟩ := publication qt out d
      have result := client Y ⟨s,v,m⟩
      rwa [extend_seq,sat_iff last,common] at result) i (other_empty qr rt m pos) a
  obtain ⟨l,out,post⟩ := check.run (spread_sees _) m
  refine ⟨l,sees_extend obs ?_ ?_,post⟩
  · intro δ j inX
    exact step_safe out (a := δ) ⟨j,sub (seen obs inX),rfl⟩
  intro g
  constructor
  · intro j
    obtain ⟨v,d⟩ := framed_decision post j
    obtain ⟨w,run,p⟩ := joint v
    change hsep _ T w at p
    rw [hsep_comm] at d p
    have eq := cell_unique _ _ (fun _ _ b c => decision_one b c) d p
    exact ⟨a,h,atH,eq.symm ▸ run⟩
  · rintro ⟨δ,w,e,run⟩
    exact (exit_iff out g).mpr ⟨δ,w,⟨w,sub (seen obs e),rfl⟩,run⟩

end
end CSL.Cmd.Settlement
