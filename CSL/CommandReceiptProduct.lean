import CSL.CommandReviewPublish

/-! A receipt and a published decision occupy separate regions.
Common and full products can be read off from the *same* visible relation.
The converse checks all possible decompositions allowed by Sep. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q t b : Loc} {v : Bool}
  {s u : Group (Heap Loc)} {A : Loc → Bool → Prop}

/-- A blank receipt and an independently varying status in the caller's slot. -/
def issued (x y : Value Loc) : HCtx Loc :=
  Sep (Upper (Atom (fun h => ∃ w, hsep (pt x w) (pt w .unit) h)))
    (Plus (Atom (pt y (.bool true))) (Atom (pt y (.bool false))))

private theorem flags (t : Loc) (s : Group (Heap Loc)) :
    Plus (Atom (pt (.loc t) (.bool true))) (Atom (pt (.loc t) (.bool false))) s ↔
      ∀ g, s.has g ↔ ∃ w, g = Heap.cell t (.bool w) := by
  rw [pt_loc,pt_loc,plus_iff]
  simp only [atom_one]
  constructor
  · rintro ⟨_,_,rfl,rfl,rfl⟩ g
    exact ⟨by rintro (e|e); exact ⟨true,e⟩; exact ⟨false,e⟩,
      by rintro ⟨(_|_),e⟩; exact .inr e; exact .inl e⟩
  · intro h
    refine ⟨_,_,Group.ext (fun g => ?_),rfl,rfl⟩
    rw [h]
    exact ⟨by rintro ⟨(_|_),e⟩; exact .inr e; exact .inl e,
      by rintro (e|e); exact ⟨true,e⟩; exact ⟨false,e⟩⟩

private theorem blank_clear (qt : q ≠ t) (bt : b ≠ t) : (blank q b).get t = none := by
  simp [blank,Heap.cell,Heap.get_other _ _ qt.symm,Heap.get_other _ _ bt.symm]

private theorem cross_flag (m : issued (.loc q) (.loc t) u)
    (i : u.has ((blank q b).join (Heap.cell t (.bool v)))) (w : Bool) :
    u.has ((blank q b).join (Heap.cell t (.bool w))) := by
  obtain ⟨l,f,p,n,d,e⟩ := m
  obtain ⟨h,_,_,eq,hL,_⟩ := (e _).mp i
  obtain ⟨x,c⟩ := upper_atom.mp p hL
  rw [cell_split q] at c
  obtain ⟨_,_,⟨j,rfl,rfl⟩,rfl⟩ := c
  have same : b = j := by
    have r := congrArg (fun z : Heap Loc => z.get q) eq
    change ((blank q b).get q).or _ = ((Heap.cell j .unit).put q (some (.loc j)) |>.get q).or _ at r
    simpa [blank] using r
  subst j
  have W := (flags t f).mp n _ |>.mpr ⟨w,rfl⟩
  exact (e _).mpr ⟨_,_,d _ hL _ W,rfl,hL,W⟩

private theorem known_pair (qt : q ≠ t)
    (legal : ∀ b v, A b v → b ≠ q ∧ b ≠ t)
    (cover : ∀ g, s.has g ↔ ∃ b v, A b v ∧ g = (blank q b).join (Heap.cell t (.bool v)))
    (i : s.has ((blank q b).join (Heap.cell t (.bool v)))) : A b v := by
  obtain ⟨j,w,a,e⟩ := (cover _).mp i
  have same : b = j := by
    have r := congrArg (fun z : Heap Loc => z.get q) e
    change ((blank q b).get q).or _ = ((blank q j).get q).or _ at r
    simpa [blank] using r
  subst j
  have r := congrArg (fun z : Heap Loc => z.get t) e
  change ((blank q b).get t).or _ = ((blank q b).get t).or _ at r
  have : v = w := by simpa [blank_clear qt (legal b w a).2] using r
  exact this.symm ▸ a


theorem issued_all (qt : q ≠ t)
    (legal : ∀ b v, A b v → b ≠ q ∧ b ≠ t)
    (cover : ∀ g, s.has g ↔ ∃ b v, A b v ∧ g = (blank q b).join (Heap.cell t (.bool v))) :
    issued (.loc q) (.loc t) s ↔ ∀ b v, A b v → ∀ w, A b w := by
  constructor
  · intro m b v a w
    apply known_pair qt legal cover
    exact cross_flag m ((cover _).mpr ⟨b,v,a,rfl⟩) w
  intro both
  obtain ⟨g,i⟩ := s.live
  obtain ⟨b,v,a,_⟩ := (cover g).mp i
  let L : Group (Heap Loc) :=
    ⟨fun h => ∃ b v, A b v ∧ h = blank q b,_,b,v,a,rfl⟩
  let R : Group (Heap Loc) :=
    ⟨fun f => ∃ w, f = Heap.cell t (.bool w),_,true,rfl⟩
  have d : ∀ h, L.has h → ∀ f, R.has f → h.disj f := by
    rintro _ ⟨j,w,m,rfl⟩ _ ⟨u,rfl⟩
    exact ((Heap.emp_disj _).put (blank_clear qt (legal j w m).2) _).symm
  refine ⟨L,R,upper_atom.mpr ?_,(flags t R).mpr (fun _ => Iff.rfl),d,?_⟩
  · rintro _ ⟨j,w,m,rfl⟩
    exact ⟨.loc j,cell_intro (Heap.get_other _ _ (legal j w m).1.symm) ⟨_,rfl,rfl⟩⟩
  intro x
  rw [cover x]
  constructor
  · rintro ⟨j,w,m,rfl⟩
    have l : L.has (blank q j) := ⟨j,w,m,rfl⟩
    have r : R.has (Heap.cell t (.bool w)) := ⟨w,rfl⟩
    exact ⟨_,_,d _ l _ r,rfl,l,r⟩
  · rintro ⟨_,_,_,rfl,⟨j,w,m,rfl⟩,⟨u,rfl⟩⟩
    exact ⟨j,u,both j w m u,rfl⟩

theorem issued_some (qt : q ≠ t)
    (legal : ∀ b v, A b v → b ≠ q ∧ b ≠ t)
    (cover : ∀ g, s.has g ↔ ∃ b v, A b v ∧ g = (blank q b).join (Heap.cell t (.bool v))) :
    Lower (issued (.loc q) (.loc t)) s ↔ ∃ b, ∀ v, A b v := by
  constructor
  · rintro ⟨u,sub,m⟩
    obtain ⟨g,i⟩ := u.live
    obtain ⟨b,v,_,rfl⟩ := (cover g).mp (sub i)
    exact ⟨b,fun w => known_pair qt legal cover (sub (cross_flag m i w))⟩
  rintro ⟨b,all⟩
  let B := fun j (_ : Bool) => j = b
  let u : Group (Heap Loc) :=
    ⟨fun g => ∃ j v, B j v ∧ g = (blank q j).join (Heap.cell t (.bool v)),_,b,true,rfl,rfl⟩
  have sub : ∀ j v, B j v → A j v := by
    intro j v e
    change j = b at e
    rw [e]
    exact all v
  refine ⟨u,?_,(issued_all qt (fun j v m => legal j v (sub j v m))
    (fun _ => Iff.rfl)).mpr (fun _ _ eq _ => eq)⟩
  rintro g ⟨j,v,m,e⟩
  exact (cover g).mpr ⟨j,v,sub j v m,e⟩

end
end CSL.Cmd.Settlement
