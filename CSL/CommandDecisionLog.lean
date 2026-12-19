import CSL.CommandLogObservation

/-! Preserve the business decision without inserting any new cell or
writing a flag before allocation. The two arms share source code.
Only the last write differs. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {d q r : Loc}
  {P Q : HCtx Loc} {c : Cmd Loc} {old : Value Loc}

def keepDecision (x y z : Value Loc) : Cmd Loc :=
  let log := logTo x y [operand| *z]
  [cmd| if: *x then ({log} ;; free(*z) ;; *z := #true)
               else ({log} ;; free(*z) ;; *z := #false)]

def auditedLog (x y z : Value Loc) (check : Cmd Loc) : Cmd Loc :=
  [cmd| *z := alloc(#()) ;; {check} ;; {keepDecision x y z}]

theorem auditedLog_source {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      auditedLog (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) (lib (ι ∘ wire))) := by
  have log := logTo_source (Loc := Loc) (n := 3) 0 1 (.load (.port 2))
  exact .seq (.alloc (.port 2) (.lit .unit)) (.seq (src.reindex wire)
    (.branch (.load (.port 0))
      (.seq log (.seq (.free (.load (.port 2))) (.store (.port 2) (.lit (.bool true)))))
      (.seq log (.seq (.free (.load (.port 2))) (.store (.port 2) (.lit (.bool false)))))))

/-- Releasing the workspace preserves the entire log contract.
Only the final write depends on the previously checked decision. -/
theorem keep_after (d : Loc) (b : Bool) {L : HCtx Loc}
    (flag : Q ⊢ᶜ Upper (Atom (fun h => h.get q = some (.bool b))))
    (log : Triple (Resource (statusSlot d) Q)
      (logTo (.loc q) (.loc r) (load (val (.loc d)))) (Resource (statusSlot d) L)) :
    Triple (Resource (statusSlot d) Q) (keepDecision (.loc q) (.loc r) (.loc d))
      (Resource (pt (.loc d) (.bool b)) L) := by
  let x := Value.loc q
  have back := close_frame (.loc d) (.bool b) L
  apply (log.bind back).congr
  rintro _ ⟨_,p,cover,_⟩ h i
  obtain ⟨g,f,_,rfl,j,_⟩ := cover _ i
  have read : load (val x) (g.join f) = some (.bool b) :=
    Heap.join_owned (upper_atom.mp (flag p) j)
  unfold keepDecision
  rw [branch,show load (val (.loc q)) (g.join f) = some (.bool b) from read]
  cases b <;> rfl

/-- A slice certified by the reviewer keeps its own retry guarantee.
The root holds the decision only after the last release. -/
theorem keep_decision (d : Loc) (b : Bool)
    (shape : Q ⊢ᶜ Upper (Atom (releasable (.loc q) (.loc r))))
    (flag : Q ⊢ᶜ Upper (Atom (fun h => h.get q = some (.bool b)))) :
    Triple (Resource (statusSlot d) Q) (keepDecision (.loc q) (.loc r) (.loc d))
      (Resource (pt (.loc d) (.bool b)) (recorded (.loc q))) := by
  let x := Value.loc q
  let y := Value.loc r
  let z := Value.loc d
  have log : Triple (Resource (statusSlot d) Q) (logTo x y (load (val z)))
      (logsBySlot x d) := by
    apply (routed_log d .skip ((skip_spec Q).weaken shape)).congr
    intro _ _ h _
    funext a u
    exact propext (seq_single _ (fun _ => Iff.rfl) u)
  exact keep_after d b flag (log.weaken (forget_destinations x d))

/-- Every contribution has its own decision and retry obligation.
Contributions are ordinary input sums, with no new variable binding. -/
theorem audited_cases {I : Type} [Nonempty I] {A : I → HCtx Loc}
    (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c (SumOf A)) (b : I → Bool)
    (shape : ∀ i, A i ⊢ᶜ Upper (Atom (releasable (.loc q) (.loc r))))
    (flag : ∀ i, A i ⊢ᶜ Upper (Atom (fun h => h.get q = some (.bool (b i))))) :
    Triple (Resource (pt (.loc d) old) P)
      (auditedLog (.loc q) (.loc r) (.loc d) c)
      (SumOf fun i => Resource (pt (.loc d) (.bool (b i))) (recorded (.loc q))) := by
  apply (open_status d old P).bind
  apply (frame check made (statusSlot d)).bind
  rw [resource_sumOf]
  exact Triple.sumOf (fun i => keep_decision d (b i) (shape i) (flag i))

/-- A final reset overrides the previous assignment, including when
the destination is invalid. -/
theorem overwrite (d : Loc) (u w : Value Loc) :
    let z := Value.loc d
    [cmd| *z := u ;; *z := w] = [cmd| *z := w] := by
  intro z
  funext h a o
  apply propext
  cases e : h.get d with
  | none => simp [seq,extend_apply,Outcome.bind_mem,store,slot,val,z,e]
  | some v =>
    have first y : [cmd| *z := u] h a y ↔ y = some (h.put d (some u)) := by
      simp [store,slot,val,z,e]
    rw [seq_single _ first]
    simp [store,slot,val,z,e]

private theorem reset_on_guard (r : Loc)
    (called : Triple P ([cmd| *#(Value.loc d) := alloc(#())] ;; c)
      (Upper (Atom (fun h => ∃ b, h.get q = some (.bool b)))))
    {s : Group (Heap Loc)} (input : P s)
    {h} (i : s.has h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    (auditedLog x y z c ;; [cmd| *z := #()]) h = managedLog x y z c h := by
  intro x y z
  let start := [cmd| *z := alloc(#())] ;; c
  let log := logTo x y (load (val z))
  let reset := [cmd| *z := #()]
  let close := [cmd| free(*z) ;; *z := #()]
  have eq : (start ;; (keepDecision x y z ;; reset)) h = (start ;; (log ;; close)) h := by
    apply same_suffix called _ input i
    rintro g ⟨b,e⟩
    have read : load (val x) g = some (.bool b) := e
    let finish := [cmd| free(*z) ;; *z := #(Value.bool b)]
    have selected : keepDecision x y z g = (log ;; finish) g := by
      unfold keepDecision
      rw [branch,read]
      cases b <;> rfl
    calc
      _ = ((log ;; finish) ;; reset) g := congrArg (extend reset) selected
      _ = _ := by simp only [finish,reset,close,z,seq_assoc,overwrite]
  simpa only [auditedLog,managedLog,start,log,reset,close,seq_assoc] using eq

/-- Resetting the root recovers the original complete outcome, at
each admitted input and each original policy. No per-input progress
assumption on the reviewer is needed. -/
theorem audited_reset (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r)))))
    {s : Group (Heap Loc)} (input : Resource (pt (.loc d) old) P s)
    {h} (i : s.has h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    (auditedLog x y z c ;; [cmd| *z := #()]) h = managedLog x y z c h := by
  intro x y z
  have called := (open_status d old P).bind (frame check made (statusSlot d))
  rw [resource_upper_atom] at called
  apply reset_on_guard r _ input i
  apply called.weaken
  intro u m
  apply upper_atom.mpr
  intro g j
  obtain ⟨l,f,_,rfl,bit,_⟩ := upper_atom.mp m j
  rcases bit with no|⟨_,yes⟩
  · exact ⟨false,Heap.join_owned (show l.get q = some (.bool false) from load_one no)⟩
  · exact ⟨true,Heap.join_owned (show l.get q = some (.bool true) from load_cell yes)⟩

/-- In the reverse direction the caller need not assume a reviewer
contract. Safety of the marked client already forces a valid guard
on every actual return from the reviewer. -/
theorem forget_decision {R : HCtx Loc}
    (test : Triple P (auditedLog (.loc q) (.loc r) (.loc d) c) Q)
    (reset : Triple Q [cmd| *#(Value.loc d) := #()] R) :
    Triple P (managedLog (.loc q) (.loc r) (.loc d) c) R := by
  apply (test.bind reset).congr
  intro s m h i
  unfold auditedLog at test
  rw [← seq_assoc] at test
  apply reset_on_guard r _ m i
  apply before_upper test
  intro _ _ a g safe _
  apply Classical.byContradiction
  intro none
  have bad : ∀ b, load (val (.loc q)) g ≠ some (.bool b) :=
    fun b e => none ⟨b,e⟩
  apply safe
  exact (branch_fault bad _ _ a _).mpr rfl

theorem decision_read {g : Heap Loc} {s : Group (Heap Loc)} {v : Value Loc}
    (mark : Resource (pt (.loc d) v) Q s) (i : s.has g) :
    g.get d = some v := by
  obtain ⟨_,_,cover,_⟩ := mark
  obtain ⟨_,f,cut,rfl,_,j⟩ := cover g i
  rw [Heap.join_comm cut]
  exact Heap.join_owned (show f.get d = some v from load_one j)

/-- Neither decision alone can account for the full marked log. -/
theorem marked_both {s : Group (Heap Loc)}
    (m : Plus (Resource (pt (.loc d) (.bool true)) Q)
      (Resource (pt (.loc d) (.bool false)) Q) s) :
    ¬ Resource (pt (.loc d) (.bool true)) Q s ∧
      ¬ Resource (pt (.loc d) (.bool false)) Q s := by
  obtain ⟨u,v,rfl,left,right⟩ := plus_iff.mp m
  obtain ⟨h,i⟩ := u.live
  obtain ⟨g,j⟩ := v.live
  constructor
  · intro only
    cases Option.some.inj ((decision_read only (show (u.union v).has g from .inr j)).symm.trans
      (decision_read right j))
  · intro only
    cases Option.some.inj ((decision_read only (show (u.union v).has h from .inl i)).symm.trans
      (decision_read left i))

/-- The right-hand condition concerns precisely the actual installed
prefix, before projecting away the allocation and the caller cells. -/
theorem audit_prefix_for {L : HCtx Loc} (accept : recorded (.loc q) ⊢ᶜ L)
    (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let I := Resource (pt z old) P
    let approved := fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h
    let rejected := pt x (.bool false)
    let out := fun b => Resource (pt z (.bool b)) L
    Triple I (auditedLog x y z c) (Plus (out true) (out false)) ↔
      Triple I ([cmd| *z := alloc(#())] ;; c)
        (Resource (statusSlot d) (Plus (Upper (Atom approved)) (Upper (Atom rejected)))) := by
  intro x y z I approved rejected out
  let W := statusSlot d
  have yes : Triple (Resource W (Upper (Atom approved))) (keepDecision x y z) (out true) := by
    apply Triple.weaken _ (resource_mono accept)
    apply keep_decision
    · exact fun _ m => upper_atom.mpr fun _ i => .inr (upper_atom.mp m i)
    · intro s m
      apply upper_atom.mpr
      intro h i
      obtain ⟨_,b⟩ := upper_atom.mp m i
      exact load_cell b
  have no : Triple (Resource W (Upper (Atom rejected))) (keepDecision x y z) (out false) := by
    apply Triple.weaken _ (resource_mono accept)
    apply keep_decision
    · exact fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i)
    · exact fun _ m => upper_atom.mpr fun _ i => load_one (upper_atom.mp m i)
  have cover := (open_status d old P).bind (frame check made W)
  rw [resource_upper_atom] at cover yes no
  unfold auditedLog
  rw [← seq_assoc,resource_plus,resource_upper_atom,resource_upper_atom]
  apply prefix_plus_iff _ yes no (fun _ => marked_both)
  apply cover.weaken
  intro s m
  apply upper_atom.mpr
  intro h i
  obtain ⟨g,f,cut,e,p,v⟩ := upper_atom.mp m i
  rcases p with neg|pos
  · exact .inr ⟨g,f,cut,e,neg,v⟩
  · exact .inl ⟨g,f,cut,e,pos,v⟩


theorem audited_prefix_iff (d : Loc) (old : Value Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let I := Resource (pt z old) P
    let approved := fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h
    let rejected := pt x (.bool false)
    let out := fun b => Resource (pt z (.bool b)) (recorded x)
    Triple I (auditedLog x y z c) (Plus (out true) (out false)) ↔
      Triple I ([cmd| *z := alloc(#())] ;; c)
        (Resource (statusSlot d) (Plus (Upper (Atom approved)) (Upper (Atom rejected)))) :=
  audit_prefix_for (fun _ m => m) d old made check

end
end CSL.Cmd.Settlement
