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


/-- An actual whole heap may contribute to several summands. Keep
only its actual compatible splits for each local contribution. -/
theorem resource_sumOf [Nonempty I] (F : HProp Loc) (A : I → HCtx Loc) :
    Resource F (SumOf A) = SumOf (fun i => Resource F (A i)) := by
  funext r
  apply propext
  constructor
  · rintro ⟨_,⟨s,rfl,a⟩,whole,part⟩
    let t (i : I) : Group (Heap Loc) := ⟨fun g => r.has g ∧ hsep (s i).has F g,by
      obtain ⟨h,m⟩ := (s i).live
      obtain ⟨f,d,b,u⟩ := part h ⟨i,m⟩
      exact ⟨_,u,h,f,d,rfl,m,b⟩⟩
    refine ⟨t,?_,fun i => ⟨s i,a i,fun _ m => m.2,?_⟩⟩
    · apply Group.ext
      intro g
      constructor
      · intro m
        obtain ⟨h,f,d,e,⟨i,v⟩,b⟩ := whole g m
        exact ⟨i,m,h,f,d,e,v,b⟩
      · rintro ⟨_,v,_⟩
        exact v
    · intro h m
      obtain ⟨f,d,b,u⟩ := part h ⟨i,m⟩
      exact ⟨f,d,b,u,h,f,d,rfl,m,b⟩
  · rintro ⟨t,rfl,parts⟩
    obtain ⟨s,e⟩ := Classical.axiomOfChoice (fun i => parts i)
    refine ⟨Group.merge s,⟨s,rfl,fun i => (e i).1⟩,?_,?_⟩
    · rintro g ⟨i,m⟩
      obtain ⟨h,f,d,x,v,b⟩ := (e i).2.1 g m
      exact ⟨h,f,d,x,⟨i,v⟩,b⟩
    · rintro h ⟨i,m⟩
      obtain ⟨f,d,b,v⟩ := (e i).2.2 h m
      exact ⟨f,d,b,i,v⟩

theorem resource_plus (F : HProp Loc) (P Q : HCtx Loc) :
    Resource F (Plus P Q) = Plus (Resource F P) (Resource F Q) := by
  unfold Plus
  rw [resource_sumOf]
  congr 1
  funext b; cases b <;> rfl

theorem resource_fusion (F : HProp Loc) (P : HCtx Loc) :
    Resource F (Fusion P) = Fusion (Resource F P) := by
  funext r
  apply propext
  constructor
  · rintro ⟨s,⟨J,inst,m⟩,w,p⟩
    refine ⟨J,inst,?_⟩
    rw [← resource_sumOf F (fun _ : J => P)]
    exact ⟨s,m,w,p⟩
  · rintro ⟨J,inst,m⟩
    rw [← resource_sumOf F (fun _ : J => P)] at m
    obtain ⟨s,u,w,p⟩ := m
    exact ⟨s,⟨J,inst,u⟩,w,p⟩


theorem resource_mono {P Q : HCtx Loc} (entail : P ⊢ᶜ Q) :
    Resource F P ⊢ᶜ Resource F Q := by
  rintro r ⟨s,p,a,b⟩
  exact ⟨s,entail p,a,b⟩

theorem resource_emp (P : HCtx Loc) : Resource emp P = P := by
  funext r
  apply propext
  constructor
  · rintro ⟨s,p,m,n⟩
    rw [hsep_emp] at m
    have e : r = s := by
      apply Group.ext
      intro h
      refine ⟨m h,fun t => ?_⟩
      obtain ⟨_,_,k,u⟩ := n h t
      cases k
      simpa using u
    exact e.symm ▸ p
  · intro p
    refine ⟨r,p,?_,fun h t => ⟨Heap.emp,Heap.disj_emp _,rfl,by simpa⟩⟩
    rw [hsep_emp]
    exact fun _ t => t

/-- Projecting two disjoint pieces in succession is the same as
projecting their separating conjunction. The intermediate group
retains all decompositions that participate in the final group. -/
theorem resource_comp (F G : HProp Loc) (P : HCtx Loc) :
    Resource F (Resource G P) = Resource (hsep F G) P := by
  funext r
  apply propext
  rw [hsep_comm F G]
  constructor
  · rintro ⟨s,⟨t,p,left,right⟩,m,n⟩
    refine ⟨t,p,?_,?_⟩
    · intro h u
      rw [← hsep_assoc]
      obtain ⟨x,f,d,rfl,k,b⟩ := m h u
      exact ⟨x,f,d,rfl,left x k,b⟩
    · intro x u
      obtain ⟨g,e,i,y⟩ := right x u
      obtain ⟨f,d,j,z⟩ := n _ y
      obtain ⟨a,b⟩ := (Heap.disj_join ..).mp d.symm
      exact ⟨g.join f,(Heap.disj_join ..).mpr ⟨e,a.symm⟩,⟨g,f,b.symm,rfl,i,j⟩,
        by rwa [← Heap.join_assoc]⟩
  · rintro ⟨t,p,m,n⟩
    let A (x : Heap Loc) := hsep t.has G x ∧ ∃ f, x.disj f ∧ F f ∧ r.has (x.join f)
    have part (h) (u : r.has h) : hsep A F h := by
      have k := m h u
      rw [← hsep_assoc] at k
      obtain ⟨x,f,d,rfl,i,j⟩ := k
      exact ⟨x,f,d,rfl,⟨i,f,d,j,u⟩,j⟩
    obtain ⟨h,i⟩ := r.live
    obtain ⟨x,_,_,_,v,_⟩ := part h i
    refine ⟨⟨A,x,v⟩,⟨t,p,fun _ t => t.1,?_⟩,part,fun _ t => t.2⟩
    intro y j
    obtain ⟨_,d,⟨g,f,e,rfl,k,l⟩,u⟩ := n y j
    obtain ⟨a,b⟩ := (Heap.disj_join ..).mp d
    exact ⟨g,a,k,⟨y,g,a,rfl,j,k⟩,f,((Heap.disj_join ..).mpr ⟨b.symm,e.symm⟩).symm,
      l,by rwa [Heap.join_assoc]⟩

end
end CSL.Cmd
