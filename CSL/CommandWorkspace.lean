import CSL.CommandFootprint

/-! A freshly allocated address can be used as a logical parameter.
The continuation is the same command for every address. It reads its
pointer through the output slot. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {F G : HProp Loc} {Q : HCtx Loc}
  {k : Cmd Loc} {e : Expr Loc}

/-- Split the actual post-allocation group by its visible witnesses.
Projection back to plain heaps never reassigns a policy to a row. -/
theorem allocate_then (p old w : Value Loc) (F : HProp Loc)
    (eval : ∀ ⦃h⦄, hsep (pt p old) F h → e h = some w)
    (next : ∀ b : Loc, Triple (Upper (Atom
      (hsep (pt p (.loc b)) (hsep (pt (.loc b) w) F)))) k Q) :
    Triple (Upper (Atom (hsep (pt p old) F))) (alloc (val p) e ;; k) (Fusion Q) := by
  apply (allocate p old w F eval).bind
  apply (Triple.alt next).fusion.strengthen
  intro r m
  let J := {h // r.has h}
  haveI : Nonempty J := by obtain ⟨h,t⟩ := r.live; exact ⟨h,t⟩
  refine ⟨J,inferInstance,fun j => Group.one j.val,Group.ext ?_,?_⟩
  · intro h
    exact ⟨fun t => ⟨⟨h,t⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.property⟩
  · intro j
    obtain ⟨x,t⟩ := upper_atom.mp m j.property
    have legal : ∃ b, x = .loc b := by
      obtain ⟨_,_,_,_,_,_,_,_,_,v,_⟩ := t
      exact pt_address v
    obtain ⟨b,rfl⟩ := legal
    exact ⟨b,upper_atom.mpr (by rintro _ rfl; exact t)⟩

/-- All contributions determine the same group, even when the two
outcomes coincide. An antichain alone would not be sufficient. -/
theorem fusion_plus_atom :
    Fusion (Plus (Atom F) (Atom G)) ⊢ᶜ Plus (Atom F) (Atom G) := by
  rintro _ ⟨J,inst,s,rfl,m⟩
  letI : Nonempty J := inst
  let i := Classical.choice inst
  have full (j) (h) : (s j).has h ↔ F h ∨ G h := by
    obtain ⟨u,v,e,a,b⟩ := plus_iff.mp (m j)
    rw [e]
    exact or_congr (a h) (b h)
  have eq : Group.merge s = s i := by
    apply Group.ext
    intro h
    exact ⟨by rintro ⟨j,t⟩; exact (full i h).mpr ((full j h).mp t),fun t => ⟨i,t⟩⟩
  rw [eq]
  exact m i


/-- Each continuation separately fixes the surviving pointer. -/
theorem probe_fusion (p w : Value Loc) :
    Triple (Upper (Atom (pt p w))) (probe p)
      (Fusion (fun r => ∃ b : Loc, Atom (pt p (.loc b)) r)) := by
  have next (b : Loc) :
      Triple (Upper (Atom (hsep (pt p (.loc b)) (hsep (pt (.loc b) .unit) emp))))
        [cmd| free(*p)] (fun r => ∃ x : Loc, Atom (pt p (.loc x)) r) := by
    rw [hsep_emp,hsep_comm]
    have k := free_at (.loc b) .unit (pt p (.loc b)) (d := load (val p))
      (by intro h m; rw [hsep_comm] at m; exact load_cell m)
    exact k.weaken (fun _ m => ⟨b,upper_unique (pt_unique _ _) m⟩)
  have t := allocate_then p w .unit emp (e := val .unit) (fun _ _ => rfl) next
  rw [hsep_emp] at t
  exact t

/-- Even a single policy can offer more than one fresh address. -/
theorem probe_varies (p : Loc) (w : Value Loc) :
    ¬ Triple (Upper (Atom (pt (.loc p) w))) (probe (.loc p))
      (fun r => ∃ b : Loc, Atom (pt (.loc p) (.loc b)) r) := by
  intro t
  obtain ⟨s,out,b,one⟩ := t.test .allFree (Heap.cell p w)
    (upper_atom.mpr (by rintro _ rfl; exact ⟨_,rfl,rfl⟩))
  obtain ⟨x,f⟩ := InfiniteLoc.fresh [p,b]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at f
  have go : s.has (Heap.cell p (.loc x)) :=
    (out.mem _).mp ((probe_cell p w .allFree _).mpr ⟨x,Heap.get_other _ _ f.1,rfl⟩)
  have e := (one _).mp go
  rw [pt_loc] at e
  have z := congrArg (fun h => Heap.get h p) e
  exact f.2 (by simpa using z)


/-- A fixed heap has no variation to correlate with the other group.
The assertion may also be impossible, in which case both sides fail. -/
theorem resource_unique (single : ∀ ⦃h g⦄, F h → F g → h = g) (P : HCtx Loc) :
    Resource F P = Sep (Atom F) P := by
  funext r
  apply propext
  constructor
  · rintro ⟨s,m,parts,all⟩
    obtain ⟨h,t⟩ := s.live
    obtain ⟨f,_,k,_⟩ := all h t
    refine ⟨⟨F,f,k⟩,s,fun _ => Iff.rfl,m,?_,?_⟩
    · intro x i y j
      obtain ⟨g,d,p,_⟩ := all y j
      exact (single p i) ▸ d.symm
    · intro x
      change r.has x ↔ hsep F s.has x
      rw [hsep_comm]
      refine ⟨parts x,?_⟩
      rintro ⟨y,g,_,rfl,i,j⟩
      obtain ⟨z,_,p,u⟩ := all y i
      exact (single p j) ▸ u
  · rintro ⟨u,s,one,m,d,whole⟩
    refine ⟨s,m,?_,?_⟩
    · intro h t
      obtain ⟨f,x,sep,rfl,i,j⟩ := (whole h).mp t
      exact ⟨x,f,sep.symm,Heap.join_comm sep,j,(one f).mp i⟩
    · intro x t
      obtain ⟨f,i⟩ := u.live
      have sep := d f i x t
      exact ⟨f,sep.symm,(one f).mp i,(whole _).mpr ⟨f,x,sep,Heap.join_comm sep.symm,i,t⟩⟩

/-- The address field is changed without inspecting the residual
group. Its contents before and after are fixed values. -/
theorem reset_slot (p old w : Value Loc) (P : HCtx Loc) :
    Triple (Resource (pt p old) P) [cmd| *p := w] (Resource (pt p w) P) := by
  rw [resource_unique (pt_unique _ _),resource_unique (pt_unique _ _)]
  have set := assign emp p old w (e := val w) (fun _ _ => rfl)
  rw [hsep_emp,hsep_emp] at set
  exact independent set (.store (.val _) (.val _)) (tight_atom _) P


/-- Adding a fixed frame to an exact local group preserves the exact
description. Applying the reverse entailment would also require that
every local heap can actually be extended. -/
theorem resource_exact (single : ∀ ⦃h g⦄, F h → F g → h = g) :
    Resource F (Atom G) ⊢ᶜ Atom (hsep F G) := by
  rw [resource_unique single]
  rintro s ⟨u,t,x,y,_,full⟩
  have l : u.has = F := funext fun h => propext (x h)
  have r : t.has = G := funext fun h => propext (y h)
  simpa only [Atom,l,r] using full


theorem resource_plus_exact {K : HProp Loc} (unique : ∀ ⦃h g⦄, F h → F g → h = g) :
    Resource F (Plus (Atom G) (Atom K)) ⊢ᶜ Plus (Atom (hsep F G)) (Atom (hsep F K)) := by
  rw [resource_plus]
  intro s m
  obtain ⟨u,v,rfl,a,b⟩ := plus_iff.mp m
  exact plus_iff.mpr ⟨u,v,rfl,resource_exact unique a,resource_exact unique b⟩

end
end CSL.Cmd
