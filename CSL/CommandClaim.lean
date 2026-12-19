import CSL.CommandLogRequirement

/-! A caller submits a one-use claim. Only a claim matching the
registered ledger can be approved. Rejected claims are released by
the reviewer. A match is released by the logging client. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r d b t : Loc}

/-- All possible claim addresses except the reserved descriptor.
Separation already rules out the head cell q. -/
def claims (q d : Loc) : HProp Loc := fun h => ∃ b, b ≠ d ∧
  hsep (pt (.loc q) (.loc b)) (pt (.loc b) .unit) h

def matchLedger (x y : Value Loc) : Cmd Loc :=
  [cmd| if: *x == y then *x := #true else (free(*x) ;; *x := #false)]

theorem matchLedger_source :
    Source (fun ι : Fin 2 → Loc => matchLedger (.loc (ι 0)) (.loc (ι 1))) := by
  unfold matchLedger
  cmd_source

theorem claim_client_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      matchLedger x y ;; logTo x y (load (val (.loc (ι 2))))) :=
  routed_log_source matchLedger_source (fun i => if i = 0 then 0 else 1)

def rejectClaim (x : Value Loc) : Cmd Loc :=
  [cmd| free(*x) ;; *x := #false]

theorem rejectClaim_source :
    Source (fun ι : Fin 1 → Loc => rejectClaim (.loc (ι 0))) :=
  .seq (.free (.load (.port 0))) (.store (.port 0) (.lit (.bool false)))

/-- A reviewer may release every ticket, even a valid one. -/
theorem reject_at (q b : Loc) :
    let x := Value.loc q
    Triple (Upper (Atom (hsep (pt x (.loc b)) (pt (.loc b) .unit)))) (rejectClaim x)
      (Upper (Atom (pt x (.bool false)))) := by
  intro x
  have release := free_at (.loc b) .unit (pt x (.loc b)) (d := load (val x))
    (by intro _ m; rw [hsep_comm] at m; exact load_cell m)
  rw [hsep_comm] at release
  have finish := assign_upper x (.loc b) (.bool false) emp (d := val x)
    (e := val (.bool false)) (fun _ _ => ⟨rfl,rfl⟩)
  rw [hsep_emp,hsep_emp] at finish
  exact release.bind finish

theorem match_registered (q r : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Upper (Atom (hsep (pt x y) (pt y .unit)))) (matchLedger x y)
      (Upper (Atom (hsep (pt x (.bool true)) (pt y .unit)))) := by
  intro x y
  apply branch_yes
  · intro s p
    exact upper_atom.mpr fun h i => by simp [equal,load_cell (upper_atom.mp p i),x,val]
  · exact assign_upper x y (.bool true) (pt y .unit)
      (d := val x) (e := val (.bool true)) (fun _ _ => ⟨rfl,rfl⟩)

theorem match_other (q : Loc) (ne : b ≠ r) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Upper (Atom (hsep (pt x (.loc b)) (pt (.loc b) .unit)))) (matchLedger x y)
      (Upper (Atom (pt x (.bool false)))) := by
  intro x y
  apply branch_no _ (reject_at q b)
  intro s p
  apply upper_atom.mpr
  intro h i
  have read : [operand| *x] h = some (.loc b) := load_cell (upper_atom.mp p i)
  change [operand| *x == y] h = _
  simp [equal,read,val,y,ne]

/-- Verification uses the existing branch, assignment, and disposal
rules. There is no load of the claim's payload. -/
theorem match_ledger (q r d : Loc) :
    Triple (Upper (Atom (claims q d))) (matchLedger (.loc q) (.loc r))
      (Upper (Atom (releasable (.loc q) (.loc r)))) := by
  let x := Value.loc q
  let y := Value.loc r
  unfold claims
  apply upper_exists
  intro b
  have strip : Upper (Atom (fun h => b ≠ d ∧ hsep (pt x (.loc b)) (pt (.loc b) .unit) h))
      ⊢ᶜ Upper (Atom (hsep (pt x (.loc b)) (pt (.loc b) .unit))) :=
    fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2
  apply Triple.strengthen _ strip
  by_cases eq : b = r
  · subst b
    exact (match_registered q r).weaken
      (fun _ m => upper_atom.mpr fun _ i => .inr ⟨.unit,upper_atom.mp m i⟩)
  · exact (match_other q eq).weaken
      (fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i))

theorem claim_room (qd : q ≠ d) (rd : r ≠ d) :
    Atom (claims q d) ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i : Fin 2, (if i = 0 then q else r) ∈ xs) ∧
        d ∉ xs ∧ within xs h)) := by
  intro s p
  apply upper_atom.mpr
  intro h i
  obtain ⟨b,bd,g,f,_,rfl,m,u⟩ := (p h).mp i
  refine ⟨[q,r,b],by simp,by simp,fun i => by split <;> simp,
    by simp [qd.symm,rd.symm,bd.symm],within.join ?_ (within.cell (by simp) .unit u)⟩
  rw [pt_loc] at m
  subst g
  intro a v j
  by_cases e : a = q
  · subst a
    rw [Heap.get_cell] at j
    cases Option.some.inj j
    exact ⟨by simp,fun z fix => by simp [fix b (by simp)]⟩
  · simp [Heap.cell,Heap.get_other _ _ e] at j

/-- The reachable log guarantee and its recovery use the very same
client, even though the whole heap group has no single spare slot. -/
theorem claim_client (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) :
    let x := Value.loc q
    let y := Value.loc r
    let client := matchLedger x y ;; logTo x y (load (val (.loc d)))
    Triple (Resource (statusSlot d) (Atom (claims q d))) client (logsBySlot x d) ∧
      (Triple (Resource (statusSlot d) (Atom (claims q d))) client
        (Upper (Atom (fun h => ∃ t, cleaned q d t h))) ↔
        Triple (Atom (claims q d)) (matchLedger x y) (Upper (Atom (releasable x y)))) := by
  intro x y client
  have e := routed_iff qr matchLedger_source (fun i => if i = 0 then q else r) (claim_room qd rd)
  exact ⟨e.1.mpr ((match_ledger q r d).strengthen (fun s m => ⟨s,Group.incl_refl _,m⟩)),e.2⟩


private theorem claim_at (qb : q ≠ b) (bd : b ≠ d) :
    claims q d ((Heap.cell q (.loc b)).join (Heap.cell b .unit)) :=
  ⟨b,bd,_,_,cell_disjoint qb _ _,rfl,by simp,by simp⟩

private theorem space (qd : q ≠ d) {h : Heap Loc} (m : claims q d h) :
    ∃ f, h.disj f ∧ statusSlot d f := by
  have hd : h.get d = none := by
    obtain ⟨b,bd,x,y,_,e,a,v⟩ := m
    simp only [pt_loc] at a v
    rw [e,a,v]
    simp [Heap.cell,Heap.get_other _ _ bd.symm,Heap.get_other _ _ qd.symm]
  exact status_room hd

/-- A single full group admits a workspace per request. Fixing one
target for the entire group makes the precondition impossible. -/
theorem changing_slots (qd : q ≠ d) :
    let F := fun t => hsep (pt (.loc d) (.loc t)) (fun g => ∃ w, pt (.loc t) w g)
    (∃ s, Resource (statusSlot d) (Atom (claims q d)) s) ∧
      ∀ t s, ¬ Resource (F t) (Atom (claims q d)) s := by
  intro F
  obtain ⟨b,away,_⟩ := InfiniteLoc.distinct [q,d]
  have fresh : b 0 ≠ q ∧ b 0 ≠ d := by simpa using away 0
  have first := claim_at fresh.1.symm fresh.2
  constructor
  · let u : Group (Heap Loc) := ⟨claims q d,_,first⟩
    let W := fun f => ∃ t, F t f
    obtain ⟨f,sep,model⟩ := space qd first
    let s : Group (Heap Loc) := ⟨hsep u.has W,_,_,f,sep,rfl,first,model⟩
    refine ⟨s,u,fun _ => Iff.rfl,fun _ m => m,?_⟩
    intro h i
    obtain ⟨g,cut,own⟩ := space qd i
    exact ⟨g,cut,own,_,g,cut,rfl,i,own⟩
  · rintro t s ⟨u,all,_,give⟩
    have vacant (h) (i : claims q d h) : t ≠ d ∧ h.get t = none := by
      obtain ⟨f,sep,⟨x,y,apart,rfl,ptr,w,slot⟩,_⟩ := give h ((all _).mpr i)
      rw [pt_loc] at ptr slot
      subst x y
      have td : t ≠ d := by rintro rfl; simpa using apart t
      refine ⟨td,(sep t).resolve_right ?_⟩
      rw [Heap.join_comm apart]
      exact by rw [Heap.join_owned (Heap.get_cell ..)]; simp
    obtain ⟨td,miss⟩ := vacant _ first
    have qt : q ≠ t := by rintro rfl; rw [Heap.join_owned (Heap.get_cell ..)] at miss; contradiction
    have free := (vacant _ (claim_at qt td)).2
    rw [Heap.join_comm (cell_disjoint qt _ _),Heap.join_owned (Heap.get_cell ..)] at free
    contradiction

end
end CSL.Cmd.Settlement
