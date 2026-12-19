import CSL.CommandLogProjection
import CSL.CommandClaim

/-! Provision and release the caller's status cell. Only the root
address is needed at the boundary. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {n : Nat}
  {c : Cmd Loc} {P : HCtx Loc}

theorem open_status (d : Loc) (old : Value Loc) (P : HCtx Loc) :
    let z := Value.loc d
    Triple (Resource (pt z old) P) [cmd| *z := alloc(#())] (Resource (statusSlot d) P) := by
  intro z
  apply (allocate_frame z old .unit P (.val _) (fun _ _ => rfl)).weaken
  apply resource_left
  rintro _ ⟨t,h,f,cut,e,ptr,cell⟩
  exact ⟨t,h,f,cut,e,ptr,.unit,cell⟩

def managedLog (x y z : Value Loc) (check : Cmd Loc) : Cmd Loc :=
  [cmd| *z := alloc(#()) ;; ({check} ;; {logTo x y [operand| *z]}) ;;
    free(*z) ;; *z := #()]

theorem managedLog_source {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      managedLog (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) (lib (ι ∘ wire))) :=
  .seq (.alloc (.port 2) (.lit .unit)) (.seq (routed_log_source src wire)
    (.seq (.free (.load (.port 2))) (.store (.port 2) (.lit .unit))))

/-- No per-request progress, fixed set of spare addresses, or
restriction on the old value of the root is used here. -/
theorem managed_log (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    Triple (Resource (pt (.loc d) old) P)
      (managedLog (.loc q) (.loc r) (.loc d) c) (retryEvidence (.loc q) (.loc d)) :=
  (open_status d old P).bind ((routed_log d made check).bind (return_status _ d))

theorem logged_claim_source : Source (fun ι : Fin 3 → Loc =>
    let x := Value.loc (ι 0)
    let y := Value.loc (ι 1)
    managedLog x y (.loc (ι 2)) (matchLedger x y)) :=
  managedLog_source matchLedger_source (fun i => if i = 0 then 0 else 1)

theorem logged_claim (q r d : Loc) (old : Value Loc) :
    Triple (Resource (pt (.loc d) old) (Atom (claims q d)))
      (managedLog (.loc q) (.loc r) (.loc d) (matchLedger (.loc q) (.loc r)))
      (retryEvidence (.loc q) (.loc d)) :=
  managed_log d old
    (matchLedger_source.program (fun i => if i = 0 then q else r))
    ((match_ledger q r d).strengthen (fun s m => ⟨s,Group.incl_refl _,m⟩))


/-- Each input can start with different obsolete root data. The
first operation is allocation, with no clearing pass over that data. -/
theorem managed_reused (d : Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    Triple (Resource (fun g => ∃ u, pt (.loc d) u g) P)
      (managedLog (.loc q) (.loc r) (.loc d) c) (retryEvidence (.loc q) (.loc d)) := by
  have openAll : Triple (Resource (fun g => ∃ u, pt (.loc d) u g) P)
      [cmd| *#(Value.loc d) := alloc(#())] (Resource (statusSlot d) P) := by
    have prog : Program [cmd| *#(Value.loc d) := alloc(#())] := .alloc (.val _) (.val _)
    apply frame_left _ prog
    exact upper_exists fun u => (frame_left_iff prog).mp (open_status d u)
  exact openAll.bind ((routed_log d made check).bind (return_status _ d))

/-- The full claim group can be supplied from one fixed root.
No spare target is part of the initial footprint. -/
theorem logged_claim_ready (q d : Loc) (old : Value Loc) :
    (∃ r, Resource (pt (.loc d) old) (Atom (claims q d)) r) ↔ q ≠ d := by
  let f := Heap.cell d old
  constructor
  · rintro ⟨r,s,m,_,give⟩ e
    obtain ⟨h,i⟩ := s.live
    obtain ⟨b,_,v⟩ := (m h).mp i
    obtain ⟨g,sep,cell,_⟩ := give h i
    have held : h.get q = some (.loc b) := load_cell v
    have other : g.get d = some old := load_one cell
    rw [e] at held
    simpa [held,other] using sep d
  · intro diff
    obtain ⟨b,away,_⟩ := InfiniteLoc.distinct [q,d]
    have fresh : b 0 ≠ q ∧ b 0 ≠ d := by simpa using away 0
    have present : ∃ h, claims q d h :=
      ⟨_,b 0,fresh.2,_,_,cell_disjoint fresh.1.symm (.loc (b 0)) .unit,rfl,by simp,by simp⟩
    let s : Group (Heap Loc) := ⟨claims q d,present⟩
    have cut {h} (i : s.has h) : h.disj f := by
      obtain ⟨a,ad,l,g,_,rfl,x,y⟩ := i
      simp only [pt_loc] at x y
      apply (beside_cell ..).mpr
      simp [x,y,Heap.cell,Heap.get_other _ _ diff.symm,Heap.get_other _ _ ad.symm]
    refine ⟨s.image (fun h => h.join f),s,fun _ => Iff.rfl,?_,?_⟩
    · rintro _ ⟨h,i,rfl⟩
      exact ⟨h,f,cut i,rfl,i,by simp [f]⟩
    · intro h i
      exact ⟨f,cut i,by simp [f],h,i,rfl⟩

end
end CSL.Cmd.Settlement
