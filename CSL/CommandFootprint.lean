import CSL.CommandFrame
import CSL.CommandUpdate
import CSL.CommandRelease

/-! Ordinary points-to reasoning inside a group. A heap existential can
be opened separately on every heap under an upper bound. The result
does not generalize to an arbitrary joint postcondition. -/
namespace CSL.Cmd
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {c : Cmd Loc} {d e : Expr Loc}
  {F G : HProp Loc} {p u w : Value Loc}

theorem resource_upper_atom (F G : HProp Loc) :
    Resource F (Upper (Atom G)) = Upper (Atom (hsep G F)) := by
  funext r
  apply propext
  rw [upper_atom]
  constructor
  · rintro ⟨s,k,m,_⟩ h a
    obtain ⟨x,f,d,rfl,i,j⟩ := m h a
    exact ⟨x,f,d,rfl,upper_atom.mp k i,j⟩
  · intro k
    let localPart (x : Heap Loc) := G x ∧ ∃ f, x.disj f ∧ F f ∧ r.has (x.join f)
    obtain ⟨g,m⟩ := r.live
    obtain ⟨x,f,d,rfl,i,j⟩ := k m
    refine ⟨⟨localPart,x,i,f,d,j,m⟩,upper_atom.mpr (fun _ a => a.1),?_,fun _ a => a.2⟩
    intro h a
    obtain ⟨y,t,o,rfl,b,l⟩ := k a
    exact ⟨y,t,o,rfl,⟨b,t,o,l,a⟩,l⟩

theorem upper_exists {A : I → HProp Loc}
    (part : ∀ i, Triple (Upper (Atom (A i))) c (Upper (Atom G))) :
    Triple (Upper (Atom (fun h => ∃ i, A i h))) c (Upper (Atom G)) := by
  apply each
  rintro h ⟨i,m⟩ a
  have one : Upper (Atom (A i)) (Group.one h) :=
    upper_atom.mpr (by rintro _ rfl; exact m)
  obtain ⟨s,t,u⟩ := (part i).test a h one
  obtain ⟨g,k⟩ := s.live
  exact ⟨t.safe,⟨g,(t.mem g).mpr k⟩,fun x b => upper_atom.mp u ((t.mem x).mp b)⟩

/-- Both the destination and the new value can depend on the old heap. -/
theorem assign_upper (p u w : Value Loc) (F : HProp Loc)
    (read : ∀ ⦃h⦄, hsep (pt p u) F h → d h = some p ∧ e h = some w) :
    Triple (Upper (Atom (hsep (pt p u) F))) (store d e)
      (Upper (Atom (hsep (pt p w) F))) := by
  apply store_upper_iff.mpr
  intro _ a
  apply upper_atom.mpr
  intro h m
  have k := upper_atom.mp a m
  refine ⟨p,u,w,(read k).1,(read k).2,?_⟩
  obtain ⟨x,y,b,rfl,i,j⟩ := k
  exact ⟨x,y,b,rfl,i,fun f o l => ⟨f,y,o.symm,Heap.join_comm o,l,j⟩⟩

theorem free_at (p w : Value Loc) (F : HProp Loc)
    (read : ∀ ⦃h⦄, hsep (pt p w) F h → d h = some p) :
    Triple (Upper (Atom (hsep (pt p w) F))) (free d) (Upper (Atom F)) := by
  apply (dispose_upper p w F).congr
  intro r m h k
  funext a z
  simp only [free,slot,val,read (upper_atom.mp m k)]

/-- A nonempty subset of a heap predicate with at most one model
contains the full model set. The uniqueness premise is on heaps. -/
theorem upper_unique (single : ∀ ⦃h g⦄, F h → F g → h = g) :
    Upper (Atom F) ⊢ᶜ Atom F := by
  intro r u h
  obtain ⟨g,m⟩ := r.live
  exact ⟨fun t => upper_atom.mp u t,fun t => (single (upper_atom.mp u m) t) ▸ m⟩

theorem pt_unique (p v : Value Loc) : ∀ ⦃h g⦄, pt p v h → pt p v g → h = g := by
  rintro _ _ ⟨i,rfl,rfl⟩ ⟨j,e,rfl⟩
  cases Value.loc.inj e
  rfl

theorem cell_unique (p v : Value Loc) (single : ∀ ⦃h g⦄, F h → F g → h = g) :
    ∀ ⦃h g⦄, hsep (pt p v) F h → hsep (pt p v) F g → h = g := by
  rintro _ _ ⟨_,_,_,rfl,b,k⟩ ⟨_,_,_,rfl,e,a⟩
  rw [pt_unique _ _ b e,single k a]

end
end CSL.Cmd
