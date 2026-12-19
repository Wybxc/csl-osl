import CSL.Vacancy

/-! What can a client with private memory establish about a library
reply? For data inputs and outputs, returning each required value on
a possibly different external heap suffices. A single safety test must
also rule out leaks and unexpected replies. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {i : Value Loc} {D : Value Loc → Prop}
  {h : Heap Loc} {x : Row Loc} {c : Comp Loc}

/-- At one input, an exact graph of results is realized separately
under each strategy, including the heap associated with each value. -/
theorem Triple.at_answers {heap : Value Loc → Heap Loc}
    (t : Triple (AtRow x) c (Atom fun v g => D v ∧ g = heap v)) (a : Allocator Loc) (z) :
    c x a z ↔ ∃ v, D v ∧ z = some (v,heap v) := by
  obtain ⟨s,m,e⟩ := t.test a x (fun _ => Iff.rfl)
  cases z with
  | none => simp [m.safe]
  | some y =>
    rw [m.mem,e]
    constructor
    · rintro ⟨u,d⟩
      exact ⟨y.1,u,congrArg some (Prod.ext rfl d)⟩
    · rintro ⟨v,u,l⟩
      cases Option.some.inj l
      exact ⟨u,rfl⟩

theorem Triple.of_answers {heap : Value Loc → Heap Loc} (nonempty : ∃ v, D v)
    (step : ∀ a z, c x a z ↔ ∃ v, D v ∧ z = some (v,heap v)) :
    Triple (AtRow x) c (Atom fun v g => D v ∧ g = heap v) := by
  obtain ⟨v,d⟩ := nonempty
  let s : Cap Loc := ⟨fun y => D y.1 ∧ y.2 = heap y.1,(v,heap v),d,rfl⟩
  apply (triple_atom_iff s).mpr
  constructor
  · intro r b t m a z hit
    have e : t = x := (b t).mp m
    subst t
    obtain ⟨w,k,f⟩ := (step a z).mp hit
    exact ⟨(w,heap w),f,k,rfl⟩
  · rintro ⟨w,g⟩ ⟨u,e⟩ r b
    change g = heap w at e; subst g
    exact ⟨x,(b _).mpr rfl,fun a => ⟨(w,heap w),(step a _).mpr ⟨w,u,rfl⟩,rfl⟩⟩

/-- Each prescribed heap is restored on every outcome. -/
theorem Prog.answers_frame (hc : Prog c)
    (t : ∀ a z, c (i,Heap.emp) a z ↔ ∃ v, D v ∧ z = some (v,Heap.emp))
    (f : Heap Loc) (a z) : c (i,f) a z ↔ ∃ v, D v ∧ z = some (v,f) := by
  have safe : ¬ c (i,Heap.emp) (a.down f) none := by simp [t]
  have sim := hc.simulates a (i,Heap.emp) f (Heap.emp_disj _) safe
  simp only [attach,Heap.emp_join] at sim
  constructor
  · intro out
    obtain ⟨u,k,e⟩ := sim.2 out
    obtain ⟨w,l,b⟩ := (t ..).mp k
    cases Option.some.inj b
    exact ⟨w,l,by simpa [attach] using e⟩
  · rintro ⟨u,m,rfl⟩
    simpa [attach] using (sim.1 ((t _ _).mpr ⟨u,m,rfl⟩)).2

/-- A resource action on an exact family of data with empty local
heaps fixes the entire set of values. Each heap separately satisfies F.
It imposes no product condition. -/
theorem resource_values {F : HProp Loc} {r : Cap Loc} :
    Resource F (Atom fun v g => D v ∧ emp g) r ↔
      (∀ x, r.has x → D x.1 ∧ F x.2) ∧ ∀ v, D v → ∃ g, r.has (v,g) := by
  constructor
  · rintro ⟨s,Z,d,m⟩
    constructor
    · intro x hx
      obtain ⟨⟨u,g⟩,f,t,rfl⟩ := (d.whole x).mp hx
      obtain ⟨l,e⟩ := (m _).mp ((d.part _).mpr ⟨f,t⟩)
      change g = Heap.emp at e
      subst g
      exact ⟨l,by simpa [attach] using (d.legal t).2⟩
    · intro v dv
      obtain ⟨f,t⟩ := (d.part _).mp ((m (v,Heap.emp)).mpr ⟨dv,rfl⟩)
      exact ⟨f,(d.whole _).mpr ⟨_,_,t,by simp [attach]⟩⟩
  · rintro ⟨all,each⟩
    obtain ⟨x,t⟩ := r.live
    let s : Cap Loc := ⟨fun y => D y.1 ∧ y.2 = Heap.emp,(x.1,Heap.emp),(all x t).1,rfl⟩
    let Z : Table Loc := fun y f => y.2 = Heap.emp ∧ r.has (y.1,f)
    refine ⟨s,Z,⟨?_,?_,?_⟩,fun _ => Iff.rfl⟩
    · rintro ⟨u,g⟩ f ⟨e,m⟩
      change g = Heap.emp at e
      subst g
      exact ⟨Heap.emp_disj _,(all _ m).2⟩
    · rintro ⟨v,g⟩
      constructor
      · exact fun m => ⟨(v,Heap.emp),g,⟨rfl,m⟩,by simp [attach]⟩
      · rintro ⟨⟨u,f⟩,l,⟨e,h⟩,b⟩
        change f = Heap.emp at e
        subst f
        rw [b]; simpa [attach] using h
    · intro y
      constructor
      · rintro ⟨d,e⟩
        obtain ⟨f,h⟩ := each _ d
        exact ⟨f,e,h⟩
      · rintro ⟨_,e,m⟩
        exact ⟨(all _ m).1,e⟩

theorem triple_resource_values_iff {P : Ctx Loc} {F : HProp Loc} (ne : ∃ v, D v) :
    Triple P c (Resource F (Atom fun v g => D v ∧ emp g)) ↔
      BoundedBy P c (fun v g => D v ∧ F g) ∧ ∀ v, D v → Forces P c (fun w _ => w = v) := by
  constructor
  · intro t
    refine ⟨t.boundedBy (fun _ u => upper_atom.mpr (fun x m => (resource_values.mp u).1 x m)),
      fun v d => t.forces ?_⟩
    intro r u
    obtain ⟨g,m⟩ := (resource_values.mp u).2 _ d
    exact lower_upper_atom.mpr ⟨(v,g),m,rfl⟩
  · rintro ⟨bound,must⟩ X ⟨r,h,a⟩
    obtain ⟨v,t⟩ := ne
    obtain ⟨s,e,u,_⟩ := (Triple.of_bound_hit bound (must v t)).run h a
    refine ⟨s,e,resource_values.mpr ⟨fun _ m => upper_atom.mp u m,?_⟩⟩
    intro w d
    obtain ⟨⟨y,g⟩,out,eq⟩ := (must w d).witness h a
    change y = w at eq
    subst y
    exact ⟨g,(e.mem _).mp out⟩

namespace HeapLang
variable {k : Var → Expr Loc} {p : Loc}

/-- The observed data predicate is unchanged by renaming. Any cell
left on the empty input could have occupied the watched position. -/
theorem recover_bound (fixed : ∀ s : Renaming Loc, s.act i = i)
    (inv : ∀ (s : Renaming Loc) u, D (s.act u) → D u) (free : h.get p = none)
    (upper : ∀ z, fromInput k (i,h) .allFree z →
      ∃ y, z = some y ∧ D y.1 ∧ y.2.get p = none) :
    BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun v g => D v ∧ emp g) := by
  rw [(fromInput_prog k).bound_at]
  rintro (_|y) run
  · obtain ⟨_,_,bad,_⟩ := lift_at_heap k fixed h p free run
    obtain ⟨_,e,_⟩ := upper none bad; contradiction
  have moved (t : Row Loc) (hit : fromInput k (i,Heap.emp) .allFree (some t)) :
      D t.1 ∧ t.2.get p = none := by
    obtain ⟨s,stay,out,_⟩ := lift_at_heap k fixed h p free hit
    obtain ⟨u,e,m,blank⟩ := upper _ out
    cases Option.some.inj e
    have b := ((Heap.join_none ..).mp blank).1
    change (s.heap t.2).get p = none at b
    rw [← stay,s.get] at b
    exact ⟨inv s _ m,by simpa using b⟩
  refine ⟨y,rfl,(moved y run).1,Heap.ext ?_⟩
  intro q
  let s := swap q p
  have ren := (fromInput_prog k).allFree ((fromInput_rename k s _ _ _).mp run)
  obtain ⟨_,blank⟩ := moved (s.onRow y) (by
    simpa only [Renaming.onRow,fixed,Renaming.emp,Option.map_some] using ren)
  change (s.heap y.2).get p = none at blank
  rw [← show s.loc q = p from swap_left _ _,s.get] at blank
  simpa using blank

/-- The upper bound can be tested on one occupied heap, and each data
reply can have a different witness heap. No per-row progress assumption
is made on any other input. -/
theorem recover_answers (fixed : ∀ s : Renaming Loc, s.act i = i)
    (data : ∀ v, D v → ∀ s : Renaming Loc, s.act v = v)
    (bound : BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun v g => D v ∧ emp g))
    (hit : ∀ v, D v → ∃ f : Heap Loc, ∀ a, ∃ y, fromInput k (i,f) a (some y) ∧ y.1 = v)
    (a z) : fromInput k (i,Heap.emp) a z ↔ ∃ v, D v ∧ z = some (v,Heap.emp) := by
  have all (a z) := bound (r := Group.one (i,Heap.emp)) (fun _ => Iff.rfl) rfl a z
  have safe (a) : ¬ fromInput k (i,Heap.emp) a none := by
    intro bad; obtain ⟨_,e,_⟩ := all a _ bad; contradiction
  constructor
  · intro run
    obtain ⟨y,e,m,b⟩ := all a z run
    exact ⟨y.1,m,e.trans (congrArg some (Prod.ext rfl b))⟩
  · rintro ⟨v,d,rfl⟩
    obtain ⟨f,out⟩ := hit v d
    obtain ⟨b,matchAll⟩ := reserve_observations a f
    have inv (s : Renaming Loc) (u) : s.act u = v ↔ u = v :=
      (congrArg (s.act u = ·) (data v d s).symm).to_iff.trans (s.act_eq u v)
    obtain ⟨y,run,m⟩ := (matchAll k i fixed safe (· = v) inv).mp (out b)
    obtain ⟨u,e,_,eq⟩ := all a _ run
    cases Option.some.inj e
    have r : y = (v,Heap.emp) := Prod.ext m eq
    rw [← r]; exact run

end HeapLang
end
end CSL
