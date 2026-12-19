import CSL.CommandFootprint

/-! A local command can act on the left of resource action too.
The untouched projection may carry any joint assertion. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {F G : HProp Loc} {c : Cmd Loc}

/-- Ordinary frame covers all possible untouched heaps. Focus on a
single such heap to keep its witness. This proof does not inspect
any policy or use an independent product. -/
theorem frame_left (call : Triple (Upper (Atom F)) c (Upper (Atom G)))
    (made : Program c) (P : HCtx Loc) :
    Triple (Resource F P) c (Resource G P) := by
  have withHeap (H : HProp Loc) :
      Triple (Upper (Atom (hsep H F))) c (Upper (Atom (hsep H G))) := by
    have t := frame call made H
    rwa [resource_upper_atom,resource_upper_atom,hsep_comm F,hsep_comm G] at t
  rintro X ⟨r,obs,s,m,cover,give⟩
  have whole : Upper (Atom (hsep s.has F)) r := upper_atom.mpr cover
  obtain ⟨u,out,post⟩ := (withHeap s.has).run obs whole
  refine ⟨u,out,s,m,fun h i => upper_atom.mp post i,?_⟩
  intro h i
  obtain ⟨f,sep,own,joined⟩ := give h i
  have hit : Lower (Upper (Atom (hsep (· = h) F))) r :=
    lower_upper_atom.mpr ⟨_,joined,h,f,sep,rfl,rfl,own⟩
  obtain ⟨v,same,_,preserved⟩ := ((withHeap s.has).focus (withHeap (· = h))).run
    obs ⟨whole,hit⟩
  rw [same.unique out] at preserved
  obtain ⟨_,j,_,g,cut,rfl,rfl,ok⟩ := lower_upper_atom.mp preserved
  exact ⟨g,cut,ok,j⟩

/-- Choosing the untouched part to be empty recovers exactly the
ordinary upper-bound contract. -/
theorem frame_left_iff (made : Program c) :
    (∀ P, Triple (Resource F P) c (Resource G P)) ↔
      Triple (Upper (Atom F)) c (Upper (Atom G)) := by
  refine ⟨fun all => ?_,fun call => frame_left call made⟩
  have t := all (Upper (Atom emp))
  rwa [resource_upper_atom,resource_upper_atom,hsep_comm emp,hsep_comm emp,
    hsep_emp,hsep_emp] at t


/-- The new cell can have a different address in each execution.
All original requests still occur in the right projection. -/
theorem allocate_frame (p old w : Value Loc) (P : HCtx Loc) {e : Expr Loc}
    (read : ReadOnly e) (given : ∀ h, pt p old h → e h = some w) :
    Triple (Resource (pt p old) P) (alloc (val p) e)
      (Resource (fun f => ∃ t, hsep (pt p (.loc t)) (pt (.loc t) w) f) P) := by
  apply frame_left _ (.alloc (.val _) read)
  have first := allocate p old w emp (e := e) (by rw [hsep_emp]; exact given)
  simp only [hsep_emp] at first
  apply first.weaken
  intro s m
  apply upper_atom.mpr
  intro h i
  obtain ⟨v,b⟩ := upper_atom.mp m i
  have address : ∃ t, v = .loc t := by
    obtain ⟨_,_,_,_,_,m⟩ := b
    exact pt_address m
  obtain ⟨t,rfl⟩ := address
  exact ⟨t,b⟩

/-- Return a one-cell workspace. The caller can reuse the same root
even when the destination and its contents varied with the request. -/
theorem close_frame (p reset : Value Loc) (P : HCtx Loc) :
    Triple (Resource (fun f => ∃ t, hsep (pt p (.loc t)) (fun g => ∃ w, pt (.loc t) w g) f) P)
      [cmd| free(*p) ;; *p := reset] (Resource (pt p reset) P) := by
  apply frame_left _ (.seq (.free (.load (.val _))) (.store (.val _) (.val _)))
  apply upper_exists
  intro t
  rw [hsep_exists]
  apply upper_exists
  intro w
  have drop := free_at (.loc t) w (pt p (.loc t)) (d := load (val p))
    (by intro _ m; rw [hsep_comm] at m; exact load_cell m)
  rw [hsep_comm] at drop
  have set := assign_upper p (.loc t) reset emp (d := val p) (e := val reset)
    (fun _ _ => ⟨rfl,rfl⟩)
  rw [hsep_emp,hsep_emp] at set
  exact drop.bind set

end
end CSL.Cmd
