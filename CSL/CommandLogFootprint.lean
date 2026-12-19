import CSL.CommandReceiptRoute

/-! How much of the log client's guarantee is needed to constrain
its reviewer? Ignore the log value, all hits, and even the identity
of the destination, retaining just the three-cell layout. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t d : Loc} {h f : Heap Loc}

/-- The log, a cleared slot and the caller's pointer to that slot. -/
def cleaned (q d t : Loc) : HProp Loc := fun h =>
  ∃ w, hsep (hsep (pt (.loc q) w) (pt (.loc t) .unit)) (pt (.loc d) (.loc t)) h

private theorem cleaned_at :
    Resource (pt (.loc d) (.loc t)) (retryEvidence (.loc q) (.loc t)) ⊢ᶜ
      Upper (Atom (cleaned q d t)) := by
  rintro s ⟨_,m,cover,_⟩
  apply upper_atom.mpr
  intro h i
  obtain ⟨g,f,a,e,j,u⟩ := cover h i
  rcases upper_atom.mp m.1 j with b|⟨_,b⟩ <;> exact ⟨_,g,f,a,e,b,u⟩

theorem logs_clean (q d : Loc) :
    logsBySlot (.loc q) d ⊢ᶜ Upper (Atom (fun h => ∃ t, cleaned q d t h)) := by
  intro s m
  apply upper_atom.mpr
  intro h i
  obtain ⟨t,j⟩ := upper_atom.mp m.1 i
  let a : Group (Heap Loc) := ⟨fun g => s.has g ∧ g.get d = some (.loc t),h,i,j⟩
  exact ⟨t,upper_atom.mp (cleaned_at (m.2 t a (fun _ => Iff.rfl))) ⟨i,j⟩⟩

private theorem describe (v : cleaned q d t h) :
    h.get d = some (.loc t) ∧ ∃ w, h.get q = some w ∧
      h = ((Heap.cell q w).join (Heap.cell t .unit)).join (Heap.cell d (.loc t)) := by
  obtain ⟨w,m⟩ := v
  constructor
  · rw [hsep_comm] at m
    exact load_cell m
  refine ⟨w,?_,?_⟩
  · rw [hsep_assoc] at m
    exact load_cell m
  · simp only [pt_loc] at m
    obtain ⟨_,_,_,rfl,⟨_,_,_,rfl,rfl,rfl⟩,rfl⟩ := m
    rfl

/-- Even when the weak postcondition existentially chooses a new
destination, the pointer in the smaller heap fixes that choice. -/
private theorem no_surplus (cut : h.disj f) (m : cleaned q d t h)
    (endState : ∃ b, cleaned q d b (h.join f)) : f = Heap.emp := by
  obtain ⟨b,v⟩ := endState
  obtain ⟨ptr,w,word,e⟩ := describe m
  obtain ⟨ptr',u,word',e'⟩ := describe v
  cases Value.loc.inj (Option.some.inj ((Heap.join_owned ptr).symm.trans ptr'))
  cases Option.some.inj ((Heap.join_owned word).symm.trans word')
  have same : h.join f = h := e'.trans e.symm
  apply Heap.ext
  intro p
  rcases cut p with left|right
  · have a := congrArg (fun x : Heap Loc => x.get p) same
    change (h.get p).or _ = h.get p at a
    rw [left] at a
    exact a
  · exact right

private theorem extract {p : Loc} {w : Value Loc} {F : HProp Loc}
    (read : h.get p = some w) (rest : F (h.put p none)) :
    hsep (pt (.loc p) w) F h :=
  (cell_split p).mpr ⟨_,Heap.get_put ..,rest,by rw [Heap.put_put,Heap.put_same read]⟩

/-- A safe stamp must read a Boolean and must be able to release
a real cell on approval. These reads force a minimal local heap. -/
private theorem needs (a : Allocator Loc) (ptr : h.get d = some (.loc t))
    (slotVal : h.get t = some .unit)
    (safe : ¬ logTo (.loc q) (.loc r) (load (val (.loc d))) h a none) :
    ∃ b : Bool, h.get q = some (.bool b) ∧ (b = true → ∃ w, h.get r = some w) := by
  have reset z : [cmd| **#(Value.loc d) := #()] h a z ↔ z = some h := by
    simp [store,slot,val,load,ptr,slotVal,Heap.put_same slotVal]
  have ok : ¬ stamp (.loc q) (.loc r) h a none :=
    fun bad => safe (.inr ⟨_,(reset _).mpr rfl,.inl ⟨rfl,.inl ⟨rfl,bad⟩⟩⟩)
  have fault : ∀ v, h.get q = v → (∀ b, v ≠ some (.bool b)) → False := by
    intro v e wrong
    apply ok
    rw [stamp,branch,show [operand| *#(Value.loc q)] h = v from e]
    cases v with
    | none => rfl
    | some v =>
      cases v with
      | bool b => exact False.elim (wrong b rfl)
      | _ => rfl
  by_cases b : ∃ v, h.get q = some (.bool v)
  · obtain ⟨v,m⟩ := b
    refine ⟨v,m,?_⟩
    rintro rfl
    cases j : h.get r with
    | some w => exact ⟨w,rfl⟩
    | none =>
      apply False.elim
      apply ok
      rw [stamp,branch,show [operand| *#(Value.loc q)] h = some (.bool true) from m]
      exact .inl ⟨rfl,by simp [free,slot,val,j]⟩
  · exact (fault _ rfl (fun v e => b ⟨v,e⟩)).elim


private theorem contains (qr : q ≠ r) (qd : q ≠ d) (qt : q ≠ t)
    (rd : r ≠ d) (rt : r ≠ t) (dt : d ≠ t)
    (ptr : h.get d = some (.loc t)) (slotVal : h.get t = some .unit)
    (decision : ∃ b : Bool, h.get q = some (.bool b) ∧ (b = true → ∃ w, h.get r = some w)) :
    hsep (hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
      (pt (.loc d) (.loc t))) (fun _ => True) h := by
  rw [hsep_comm _ (pt (.loc d) _),hsep_assoc]
  apply extract ptr
  rw [hsep_comm _ (pt (.loc t) _),hsep_assoc]
  apply extract (by rw [Heap.get_other _ _ dt.symm,slotVal])
  obtain ⟨b,flag,paid⟩ := decision
  let u := (h.put d none).put t none
  have bit : u.get q = some (.bool b) := by
    unfold u
    rw [Heap.get_other _ _ qt, Heap.get_other _ _ qd,flag]
  cases b with
  | false =>
    obtain ⟨g,f,sep,e,no,_⟩ := extract (F := fun _ => True) bit trivial
    exact ⟨g,f,sep,e,.inl no,trivial⟩
  | true =>
    obtain ⟨w,ledger⟩ := paid rfl
    have account : (u.put q none).get r = some w := by
      simp only [u,Heap.get_other _ _ qr.symm,Heap.get_other _ _ rt,Heap.get_other _ _ rd,ledger]
    have fit : hsep (hsep (pt (.loc q) (.bool true)) (pt (.loc r) w)) (fun _ => True) u := by
      rw [hsep_assoc]
      exact extract bit (extract account trivial)
    obtain ⟨g,f,sep,e,yes,_⟩ := fit
    exact ⟨g,f,sep,e,.inr ⟨w,yes⟩,trivial⟩

private theorem log_one (q r d t : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let D := pt (.loc d) z
    Triple (Upper (Atom (hsep (hsep (releasable x y) (pt z .unit)) D)))
      (logTo x y (load (val (.loc d)))) (Upper (Atom (cleaned q d t))) := by
  intro x y z D
  have direct : Triple (Resource (pt z .unit) (Upper (Atom (releasable x y))))
      (logTo x y (val z)) (retryEvidence x z) :=
    ((initialize_iff t .unit).mpr (log_decisions q r t)).strengthen
      (resource_left (fun _ m => ⟨.unit,m⟩))
  have made : Program (logTo x y (val z)) :=
    (logTo_source (Loc := Loc) (n := 3) 0 1 (.port 2)).program
      (fun i => if i = 0 then q else if i = 1 then r else t)
  have result := (frame_rewrite (F := D) (d := logTo x y (load (val (.loc d))))
    made direct (by
      intro f v
      unfold D z at v
      rw [pt_loc] at v
      subst f
      exact logTo_agrees q r d t)).1
  rw [resource_upper_atom,resource_upper_atom] at result
  exact result.weaken cleaned_at

private theorem log_minimum (qr : q ≠ r) (qd : q ≠ d) (qt : q ≠ t)
    (rd : r ≠ d) (rt : r ≠ t) (dt : d ≠ t)
    (ptr : h.get d = some (.loc t)) (slotVal : h.get t = some .unit)
    (a : Allocator Loc)
    (safe : ¬ logTo (.loc q) (.loc r) (load (val (.loc d))) h a none)
    (minimal : ∀ g f, g.disj f → cleaned q d t g →
      logTo (.loc q) (.loc r) (load (val (.loc d))) h a (some (g.join f)) → f = Heap.emp) :
    hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
      (pt (.loc d) (.loc t)) h := by
  obtain ⟨l,f,cut,rfl,model,_⟩ :=
    contains qr qd qt rd rt dt ptr slotVal (needs a ptr slotVal safe)
  obtain ⟨s,obs,m⟩ := (log_one q r d t).test (a.down f) l
    (upper_atom.mpr (by rintro _ rfl; exact model))
  obtain ⟨g,i⟩ := s.live
  have step := (obs.mem g).mpr i
  have legal : Program (logTo (.loc q) (.loc r) (load (val (.loc d)))) :=
    (logTo_source (Loc := Loc) (n := 3) 0 1 (.load (.port 2))).program
      (fun i => if i = 0 then q else if i = 1 then r else d)
  have sim := legal.simulates a l f cut obs.safe
  have gone := minimal g f (sim.1 step) (upper_atom.mp m i) ((sim.2 _).mpr ⟨g,step,rfl⟩)
  rwa [gone,Heap.join_emp]

/-- On a supplied workspace, success with no surplus implies precisely
the local footprint. Only a single policy is needed for this direction. -/
theorem log_needs (qr : q ≠ r) (qd : q ≠ d) (qt : q ≠ t)
    (rd : r ≠ d) (rt : r ≠ t) (dt : d ≠ t)
    (ptr : h.get d = some (.loc t)) (slotVal : h.get t = some .unit)
    (a : Allocator Loc)
    (safe : ¬ logTo (.loc q) (.loc r) (load (val (.loc d))) h a none)
    (finish : ∀ g, logTo (.loc q) (.loc r) (load (val (.loc d))) h a (some g) →
      ∃ b, cleaned q d b g) :
    hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
      (pt (.loc d) (.loc t)) h := by
  apply log_minimum qr qd qt rd rt dt ptr slotVal a safe
  exact fun _ _ cut m step => no_surplus cut m (finish _ step)

/-- Only the number of live cells is checked. No distinguished key,
type of payload, or positive reachability test is specified. -/
def twoCells : HProp Loc := fun g => ∃ x u y v, hsep (pt x u) (pt y v) g

private theorem two_keys (m : twoCells h) :
    ∃ x y, x ≠ y ∧ ∀ p, h.get p ≠ none ↔ p = x ∨ p = y := by
  obtain ⟨_,u,_,v,_,_,cut,rfl,⟨x,rfl,rfl⟩,⟨y,rfl,rfl⟩⟩ := m
  refine ⟨x,y,?_,?_⟩
  · rintro rfl; simpa using cut x
  intro p
  by_cases px : p = x
  · subst p; simp
  by_cases py : p = y
  · subst p; simp
  simp [Heap.cell,Heap.get_other _ _ px,Heap.get_other _ _ py,px,py]

theorem twoCells.no_surplus (cut : h.disj f) (m : twoCells h)
    (result : twoCells (h.join f)) : f = Heap.emp := by
  obtain ⟨x,y,ne,small⟩ := two_keys m
  obtain ⟨u,v,_,big⟩ := two_keys result
  have live (p) (on : h.get p ≠ none) : p = u ∨ p = v :=
    (big p).mp fun e => on ((Heap.join_none ..).mp e).1
  have left := live x ((small x).mpr (.inl rfl))
  have right := live y ((small y).mpr (.inr rfl))
  apply Heap.ext
  intro p
  change f.get p = none
  apply Classical.byContradiction
  intro held
  have pos := (big p).mp fun e => held ((Heap.join_none ..).mp e).2
  have extra := (cut p).resolve_right held
  apply (small p).mpr _ extra
  rcases left with rfl|rfl <;> rcases right with rfl|rfl <;> first
    | exact (ne rfl).elim
    | exact pos
    | exact pos.symm

private theorem close_two (q d t : Loc) :
    Triple (Upper (Atom (cleaned q d t))) [cmd| free(*#(Value.loc d)) ;; *#(Value.loc d) := #()]
      (Upper (Atom twoCells)) := by
  have close := close_frame (.loc d) .unit
    (Upper (Atom (fun h => ∃ w, pt (.loc q) w h)))
  rw [resource_upper_atom,resource_upper_atom] at close
  apply (close.weaken _).strengthen
  · intro s m
    apply upper_atom.mpr
    intro g i
    obtain ⟨w,v⟩ := upper_atom.mp m i
    rw [hsep_assoc,hsep_comm (pt (.loc t) .unit)] at v
    obtain ⟨l,b,cut,e,p,c⟩ := v
    obtain ⟨x,y,dis,eq,j,r⟩ := c
    exact ⟨l,b,cut,e,⟨w,p⟩,t,x,y,dis,eq,j,.unit,r⟩
  · intro s m
    apply upper_atom.mpr
    intro g i
    obtain ⟨x,y,cut,e,⟨w,p⟩,v⟩ := upper_atom.mp m i
    exact ⟨_,w,_,_,x,y,cut,e,p,v⟩

/-- Returning the target and checking only the final heap size is
enough. Any extra cell survives the whole local continuation. -/
theorem closed_log_needs (qr : q ≠ r) (qd : q ≠ d) (qt : q ≠ t)
    (rd : r ≠ d) (rt : r ≠ t) (dt : d ≠ t)
    (ptr : h.get d = some (.loc t)) (slotVal : h.get t = some .unit)
    (a : Allocator Loc)
    (safe : ¬ (logTo (.loc q) (.loc r) (load (val (.loc d))) ;;
      [cmd| free(*#(Value.loc d)) ;; *#(Value.loc d) := #()]) h a none)
    (finish : ∀ g, (logTo (.loc q) (.loc r) (load (val (.loc d))) ;;
      [cmd| free(*#(Value.loc d)) ;; *#(Value.loc d) := #()]) h a (some g) → twoCells g) :
    hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
      (pt (.loc d) (.loc t)) h := by
  apply log_minimum qr qd qt rd rt dt ptr slotVal a
    (fun bad => safe (seq_fault.mpr (.inl bad)))
  intro g f cut m step
  obtain ⟨s,obs,bound⟩ := (close_two q d t).test (a.down f) g
    (upper_atom.mpr (by rintro _ rfl; exact m))
  obtain ⟨u,i⟩ := s.live
  have exit := (obs.mem u).mpr i
  have made : Program [cmd| free(*#(Value.loc d)) ;; *#(Value.loc d) := #()] :=
    .seq (.free (.load (.val _))) (.store (.val _) (.val _))
  have sim := made.simulates a g f cut obs.safe
  exact twoCells.no_surplus (sim.1 exit) (upper_atom.mp bound i)
    (finish _ (seq_normal.mpr ⟨_,step,(sim.2 _).mpr ⟨u,exit,rfl⟩⟩))

end
end CSL.Cmd.Settlement
