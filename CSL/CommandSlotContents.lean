import CSL.CommandWorkspace

/-! A reserved status slot is to be overwritten. A different old
value can be absorbed into the policy during a local call. The
policy is changed once per occurrence, never during the call. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {t : Loc} {h : Heap Loc} {w : Value Loc}
  {c k : Cmd Loc} {P Q R : HCtx Loc}

theorem resource_left {F G : HProp Loc} (sub : ∀ h, F h → G h) :
    Resource F P ⊢ᶜ Resource G P := by
  rintro r ⟨s,p,cover,give⟩
  refine ⟨s,p,?_,?_⟩
  · intro h i
    obtain ⟨l,f,d,e,b,w⟩ := cover h i
    exact ⟨l,f,d,e,b,sub _ w⟩
  · intro h i
    obtain ⟨f,d,m,j⟩ := give h i
    exact ⟨f,d,sub _ m,j⟩

theorem beside_cell (h : Heap Loc) (t : Loc) (w : Value Loc) :
    h.disj (Heap.cell t w) ↔ h.get t = none :=
  ⟨fun d => (d t).resolve_right (by simp),fun i => ((Heap.emp_disj _).put i _).symm⟩

theorem add_cell (free : h.get t = none) (w : Value Loc) :
    h.join (Heap.cell t w) = h.put t (some w) := by
  rw [Heap.join_comm ((beside_cell ..).mpr free)]
  simpa only [Heap.cell,Heap.emp_join] using (Heap.put_join (h := Heap.emp) free (some w)).symm

/-- The same replacement policy works for every test value placed in
the reserved slot. There is no restriction on the original content,
which may itself hold pointers. -/
theorem slot_policy (a : Allocator Loc) (t : Loc) (w : Value Loc) :
    ∃ b : Allocator Loc, ∀ u, b.down (Heap.cell t u) = a.down (Heap.cell t w) := by
  let set (h : Heap Loc) := h.put t ((h.get t).map (fun _ => w))
  have clear (h : Heap Loc) (p) (vacant : (set h).get p = none) : h.get p = none := by
    by_cases eq : p = t
    · subst p; simpa [set] using vacant
    · rwa [show (set h).get p = h.get p from Heap.get_other _ _ eq] at vacant
  let b : Allocator Loc := ⟨fun h => a.offers (set h),fun h => a.ready (set h),
    fun h p o => clear h p (a.clear o)⟩
  refine ⟨b,fun u => ?_⟩
  suffices (b.down (Heap.cell t u)).offers = (a.down (Heap.cell t w)).offers by
    generalize b.down (Heap.cell t u) = x, a.down (Heap.cell t w) = y at *
    cases x; cases y; cases this; rfl
  funext h
  by_cases free : h.get t = none
  · rw [Allocator.down_offers _ ((beside_cell ..).mpr free),
        Allocator.down_offers _ ((beside_cell ..).mpr free),add_cell free,add_cell free]
    simp [b,set]
  · simp only [Allocator.down,beside_cell,ite_eq_right free]


private theorem overwrite_run (made : Program c) (a b : Allocator Loc) (u : Value Loc)
    (same : b.down (Heap.cell t u) = a.down (Heap.cell t w))
    (free : h.get t = none) (safe : ¬ c h (a.down (Heap.cell t w)) none)
    (erase : ∀ g, c h (a.down (Heap.cell t w)) (some g) → g.get t = none →
      k (g.join (Heap.cell t w)) a = k (g.join (Heap.cell t u)) b) :
    (c ;; k) (h.join (Heap.cell t w)) a = (c ;; k) (h.join (Heap.cell t u)) b := by
  have left := made.simulates a h (Heap.cell t w) ((beside_cell ..).mpr free) safe
  have right := made.simulates b h (Heap.cell t u) ((beside_cell ..).mpr free) (same.symm ▸ safe)
  rw [same] at right
  funext z
  apply propext
  simp only [seq,extend_apply,Outcome.bind_mem,left.2,right.2,reduceCtorEq,and_false,
    exists_false,false_or,Option.some.injEq]
  constructor
  · rintro ⟨_,⟨g,i,rfl⟩,m⟩
    exact ⟨_,⟨g,i,rfl⟩,by rwa [← erase g i ((beside_cell ..).mp (left.1 i))]⟩
  · rintro ⟨_,⟨g,i,rfl⟩,m⟩
    exact ⟨_,⟨g,i,rfl⟩,by rwa [erase g i ((beside_cell ..).mp (left.1 i))]⟩

/-- One fixed initial content suffices to check all initial contents,
even when the value depends on the local heap. The final operation k
must erase the distinction on every possible local exit, under the
two policies with equal local restrictions. The comparison includes faults. -/
theorem old_slot_iff (made : Program c) (call : Triple P c Q)
    (t : Loc) (u : Value Loc)
    (erase : ∀ s, Q s → ∀ g, s.has g → g.get t = none → ∀ w, ∀ a b : Allocator Loc,
      b.down (Heap.cell t u) = a.down (Heap.cell t w) →
      k (g.join (Heap.cell t w)) a = k (g.join (Heap.cell t u)) b) :
    Triple (Resource (fun f => ∃ w, pt (.loc t) w f) P) (c ;; k) R ↔
      Triple (Resource (pt (.loc t) u) P) (c ;; k) R := by
  constructor
  · exact fun all => all.strengthen (resource_left (fun _ m => ⟨u,m⟩))
  rintro test X ⟨r,obs,s,p,cover,give⟩
  obtain ⟨v,out,d⟩ := call.run (spread_sees _) p
  have move (h) (i : s.has h) (free : h.get t = none) (w) (a) :
      ∃ b, (c ;; k) (h.join (Heap.cell t w)) a = (c ;; k) (h.join (Heap.cell t u)) b := by
    obtain ⟨b,pol⟩ := slot_policy a t w
    have x : spread s (a.down (Heap.cell t w)) (some h) := ⟨h,i,rfl⟩
    exact ⟨b,overwrite_run made a b u (pol u) free (step_safe out x)
      (fun g j clear => erase v d g ((exit_iff out g).mpr ⟨_,h,x,j⟩) clear w a b (pol u))⟩
  let T := Heap.cell t u
  let Y : Collect Loc (Heap Loc) := fun b z =>
    ∃ a g h, X a (some g) ∧ s.has h ∧ h.get t = none ∧ z = some (h.join T) ∧
      (c ;; k) g a = (c ;; k) (h.join T) b
  have matchX {a g} (j : X a (some g)) :
      ∃ b h, Y b (some h) ∧ (c ;; k) g a = (c ;; k) h b := by
    obtain ⟨h,f,split,rfl,i,w,m⟩ := cover g (seen obs j)
    rw [pt_loc] at m
    subst f
    have free := (beside_cell ..).mp split
    obtain ⟨b,e⟩ := move h i free w a
    exact ⟨b,_,⟨a,_,h,j,i,free,rfl,e⟩,e⟩
  let group := s.image (fun h => h.join T)
  have initial : Sees Y group := by
    constructor
    · rintro ⟨_,_,_,_,_,_,_,e,_⟩; contradiction
    intro g
    constructor
    · rintro ⟨_,_,_,h,_,i,_,eq,_⟩
      exact ⟨h,i,Option.some.inj eq⟩
    · rintro ⟨h,i,rfl⟩
      obtain ⟨f,split,⟨w,m⟩,j⟩ := give h i
      rw [pt_loc] at m
      subst f
      obtain ⟨a,x⟩ := origin obs j
      have free := (beside_cell ..).mp split
      obtain ⟨b,e⟩ := move h i free w a
      exact ⟨b,a,_,h,x,i,free,rfl,e⟩
  have ready : Resource (pt (.loc t) u) P group := by
    have live h (i : s.has h) : h.disj T := by
      obtain ⟨_,split,⟨w,m⟩,_⟩ := give h i
      rw [pt_loc] at m
      subst_vars
      exact (beside_cell ..).mpr ((beside_cell ..).mp split)
    refine ⟨s,p,?_,fun h i => ⟨T,live h i,by simp [T],h,i,rfl⟩⟩
    rintro _ ⟨h,i,rfl⟩
    exact ⟨h,T,live h i,rfl,i,by simp [T]⟩
  obtain ⟨w,ok,post⟩ := test.run initial ready
  refine ⟨w,sees_extend obs ?_ ?_,post⟩
  · intro a g j
    obtain ⟨b,h,l,e⟩ := matchX j
    rw [e]
    exact step_safe ok l
  intro y
  rw [exit_iff ok]
  constructor
  · rintro ⟨b,_,⟨a,g,h,j,_,_,eq,e⟩,run⟩
    cases Option.some.inj eq
    exact ⟨a,g,j,by rwa [e]⟩
  · rintro ⟨a,g,j,run⟩
    obtain ⟨b,h,l,e⟩ := matchX j
    exact ⟨b,h,l,by rwa [← e]⟩


theorem write_old_slot {e : Expr Loc} {v : Value Loc}
    (read : ReadOnly e) (ok : e h = some v) (free : h.get t = none)
    (w : Value Loc) (a : Allocator Loc) (z) :
    store (val (.loc t)) e (h.join (Heap.cell t w)) a z ↔
      z = some (h.put t (some v)) := by
  have old : (h.join (Heap.cell t w)).get t = some w := by
    rw [add_cell free,Heap.get_put]
  rw [store,read.frame ((beside_cell ..).mpr free) ok,slot_val t old]
  simp [add_cell free]

/-- An ordinary assignment using only the local output erases the
old contents. Neither the old value nor the intermediate return of
the expression needs to be bound in a public triple. -/
theorem write_slot_iff {e : Expr Loc} (made : Program c) (call : Triple P c Q)
    (t : Loc) (u : Value Loc) (read : ReadOnly e)
    (total : Q ⊢ᶜ Upper (Atom (fun h => ∃ v, e h = some v))) :
    Triple (Resource (fun f => ∃ w, pt (.loc t) w f) P) (c ;; store (val (.loc t)) e) R ↔
      Triple (Resource (pt (.loc t) u) P) (c ;; store (val (.loc t)) e) R := by
  apply old_slot_iff made call
  intro s m g i free w a b _
  obtain ⟨v,ok⟩ := upper_atom.mp (total m) i
  funext z
  exact propext ((write_old_slot read ok free w a z).trans (write_old_slot read ok free u b z).symm)

/-- More code can be included when that code cannot distinguish
the two policies on the overwritten heap. -/
theorem write_then_iff {e : Expr Loc} (made : Program c) (call : Triple P c Q)
    (t : Loc) (u : Value Loc) (read : ReadOnly e)
    (total : Q ⊢ᶜ Upper (Atom (fun h => ∃ v, e h = some v)))
    (next : ∀ s, Q s → ∀ g, s.has g → g.get t = none → ∀ v, e g = some v →
      ∀ w, ∀ a b : Allocator Loc, b.down (Heap.cell t u) = a.down (Heap.cell t w) →
        k (g.put t (some v)) a = k (g.put t (some v)) b) :
    Triple (Resource (fun f => ∃ w, pt (.loc t) w f) P)
        (c ;; (store (val (.loc t)) e ;; k)) R ↔
      Triple (Resource (pt (.loc t) u) P) (c ;; (store (val (.loc t)) e ;; k)) R := by
  apply old_slot_iff made call
  intro s m g i free w a b same
  obtain ⟨v,ok⟩ := upper_atom.mp (total m) i
  funext z
  apply propext
  rw [seq_single _ (write_old_slot read ok free w a),seq_single _ (write_old_slot read ok free u b),
    next s m g i free v ok w a b same]


/-- An explicit initialization removes any condition on subsequent
code. The touched slot is outside the local group, which is preserved
exactly, even when the old values depend on its members. -/
theorem initialize_slot (P : HCtx Loc) (t : Loc) (u : Value Loc) :
    Triple (Resource (fun f => ∃ w, pt (.loc t) w f) P) (store (val (.loc t)) (val u))
      (Resource (pt (.loc t) u) P) := by
  apply Triple.image (fun h => h.put t (some u))
  · rintro _ ⟨_,_,cover,_⟩ h i a z
    obtain ⟨g,f,d,rfl,_,w,m⟩ := cover h i
    rw [pt_loc] at m
    subst f
    have read : (g.join (Heap.cell t w)).get t = some w := by
      rw [Heap.join_comm d]
      exact Heap.join_owned (Heap.get_cell ..)
    simp [store,slot_val t read,val]
  rintro r ⟨s,p,cover,give⟩
  have put {g f} (d : Heap.disj g f) {w} (m : pt (.loc t) w f) :
      g.disj (Heap.cell t u) ∧ (g.join f).put t (some u) = g.join (Heap.cell t u) := by
    rw [pt_loc] at m
    subst f
    have free := (beside_cell ..).mp d
    exact ⟨(beside_cell ..).mpr free,by rw [add_cell free,Heap.put_put,add_cell free]⟩
  refine ⟨s,p,?_,?_⟩
  · rintro _ ⟨h,i,rfl⟩
    obtain ⟨g,f,d,rfl,j,w,m⟩ := cover h i
    exact ⟨_,_,(put d m).1,(put d m).2,j,by simp⟩
  · intro h i
    obtain ⟨f,d,⟨w,m⟩,j⟩ := give h i
    exact ⟨_,(put d m).1,by simp,_,j,(put d m).2.symm⟩

theorem initialize_iff (t : Loc) (u : Value Loc) :
    Triple (Resource (fun f => ∃ w, pt (.loc t) w f) P)
        (store (val (.loc t)) (val u) ;; k) R ↔
      Triple (Resource (pt (.loc t) u) P) k R := by
  refine ⟨?_,fun spec => (initialize_slot P t u).bind spec⟩
  intro all
  have warm : Triple (Resource (pt (.loc t) u) P)
      (store (val (.loc t)) (val u) ;; k) R :=
    all.strengthen (resource_left (fun _ m => ⟨u,m⟩))
  apply warm.congr
  rintro _ ⟨_,_,cover,_⟩ h i
  obtain ⟨g,f,d,rfl,_,m⟩ := cover h i
  rw [pt_loc] at m
  subst f
  have free := (beside_cell ..).mp d
  funext a z
  apply propext
  rw [seq_single _ (write_old_slot (.val _) (v := u) rfl free u a),add_cell free]

end
end CSL.Cmd
