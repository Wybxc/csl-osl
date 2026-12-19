import CSL.CommandUpdate

/-! Infer what a prefix must establish from a client that distinguishes
two outcomes. The implication back to a prefix contract uses the actual
intermediate execution family. No expressibility of arbitrary cuts is
assumed. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q R : HCtx Loc}
  {F G : HProp Loc} {c k : Cmd Loc}

/-- Overlap is allowed. A covering upper bound by itself would
also allow groups missing one of the two contributions. -/
theorem plus_upper_iff {s : Group (Heap Loc)} :
    Plus (Upper (Atom F)) (Upper (Atom G)) s ↔
      Upper (Atom (fun h => F h ∨ G h)) s ∧
      Lower (Upper (Atom F)) s ∧ Lower (Upper (Atom G)) s := by
  constructor
  · intro m
    obtain ⟨x,y,rfl,u,v⟩ := plus_iff.mp m
    refine ⟨upper_atom.mpr ?_,⟨x,fun _ t => .inl t,u⟩,⟨y,fun _ t => .inr t,v⟩⟩
    rintro h (t|t)
    · exact .inl (upper_atom.mp u t)
    · exact .inr (upper_atom.mp v t)
  · rintro ⟨cover,hit,other⟩
    let x : Group (Heap Loc) := ⟨fun h => s.has h ∧ F h,lower_upper_atom.mp hit⟩
    let y : Group (Heap Loc) := ⟨fun h => s.has h ∧ G h,lower_upper_atom.mp other⟩
    refine plus_iff.mpr ⟨x,y,Group.ext ?_,upper_atom.mpr (fun _ t => t.2),
      upper_atom.mpr (fun _ t => t.2)⟩
    intro h
    constructor
    · intro t
      exact (upper_atom.mp cover t).imp (fun u => ⟨t,u⟩) (fun u => ⟨t,u⟩)
    · rintro (t|t) <;> exact t.1

/-- If neither class can produce the joint postcondition alone,
a covered prefix must and need only produce both classes. The
continuation contracts are ordinary triples on groups. -/
theorem prefix_plus_iff
    (cover : Triple P c (Upper (Atom (fun h => F h ∨ G h))))
    (left : Triple (Upper (Atom F)) k Q) (right : Triple (Upper (Atom G)) k R)
    (distinguish : ∀ u, Plus Q R u → ¬ Q u ∧ ¬ R u) :
    Triple P (c ;; k) (Plus Q R) ↔ Triple P c (Plus (Upper (Atom F)) (Upper (Atom G))) := by
  refine ⟨?_,fun t => t.bind (left.plus right)⟩
  intro t X m
  obtain ⟨s,y,valid⟩ := cover X m
  have finish := t X m
  rw [extend_seq] at finish
  obtain ⟨u,z,post⟩ := finish
  obtain ⟨l,r⟩ := distinguish u post
  refine ⟨s,y,plus_upper_iff.mpr ⟨valid,?_,?_⟩⟩
  · apply Classical.byContradiction
    intro absent
    apply r
    apply (sat_iff z R).mp
    refine right _ ⟨s,y,upper_atom.mpr ?_⟩
    intro h i
    exact (upper_atom.mp valid i).resolve_left fun f => absent (lower_upper_atom.mpr ⟨h,i,f⟩)
  · apply Classical.byContradiction
    intro absent
    apply l
    apply (sat_iff z Q).mp
    refine left _ ⟨s,y,upper_atom.mpr ?_⟩
    intro h i
    exact (upper_atom.mp valid i).resolve_right fun g => absent (lower_upper_atom.mpr ⟨h,i,g⟩)

/-- Specialization to disjoint exact heap postconditions, such as
two distinct final ledger balances. -/
theorem prefix_atom_iff {A B : HProp Loc}
    (cover : Triple P c (Upper (Atom (fun h => F h ∨ G h))))
    (left : Triple (Upper (Atom F)) k (Atom A)) (right : Triple (Upper (Atom G)) k (Atom B))
    (disjoint : ∀ h, A h → B h → False) :
    Triple P (c ;; k) (Plus (Atom A) (Atom B)) ↔
      Triple P c (Plus (Upper (Atom F)) (Upper (Atom G))) := by
  apply prefix_plus_iff cover left right
  intro u m
  obtain ⟨s,t,rfl,x,y⟩ := plus_iff.mp m
  obtain ⟨h,a⟩ := s.live
  obtain ⟨g,b⟩ := t.live
  exact ⟨fun z => disjoint g ((z g).mp (.inr b)) ((y g).mp b),
    fun z => disjoint h ((x h).mp a) ((z h).mp (.inl a))⟩

end
end CSL.Cmd
