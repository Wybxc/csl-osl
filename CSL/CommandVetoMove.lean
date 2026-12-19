import CSL.CommandLogDelivery

/-! A risk veto may run before the log, even though its two possible
answers are needed *together* after the log. Move the choice past the
common normalization. The changing service is specified by ordinary
triples and may itself use allocation. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

theorem seq_either {S : Type} (c k l : Comp Loc S) :
    (c ;; either k l) = either (c ;; k) (c ;; l) := by
  funext h a o
  apply propext
  simp only [either_eval,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (bad|⟨g,i,u|v⟩)
    · exact .inl (.inl bad)
    · exact .inl (.inr ⟨g,i,u⟩)
    · exact .inr (.inr ⟨g,i,v⟩)
  · rintro ((bad|⟨g,i,u⟩)|(bad|⟨g,i,v⟩))
    · exact .inl bad
    · exact .inr ⟨g,i,.inl u⟩
    · exact .inl bad
    · exact .inr ⟨g,i,.inr v⟩

namespace Settlement
variable {q r d t : Loc} {c k : Cmd Loc} {P : HCtx Loc}

/-- The approval ledger need not be an integer, and its value is
irrelevant. A denial is already a valid veto of a denial. -/
theorem veto_contract (q r : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let A := fun b => Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))
    ∀ b, Triple (A b) (veto x y) (Plus (A b) (A false)) := by
  intro x y A b
  cases b
  · apply branch_no _ ((skip_spec _).weaken _)
    · exact fun s m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2
    intro s m
    exact plus_iff.mpr ⟨s,s,Group.ext fun _ => or_self_iff.symm,m,m⟩
  · apply branch_yes
    · exact fun s m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2
    apply (skip_spec _).either
    have reset := assign_upper x (.bool true) (.bool false) emp
      (d := val x) (e := val _) (fun _ _ => ⟨rfl,rfl⟩)
    rw [hsep_emp,hsep_emp] at reset
    apply Triple.bind _ (reset.weaken _)
    · have drop : Triple (Upper (Atom (fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h)))
          [cmd| free(y)] (Upper (Atom (pt x (.bool true)))) := by
        apply upper_exists
        intro w
        rw [hsep_comm]
        exact dispose_upper _ _ _
      apply drop.strengthen
      intro s m
      apply upper_atom.mpr
      intro h i
      obtain ⟨no|yes,read⟩ := upper_atom.mp m i
      · have e : h.get q = some (.bool false) := load_one no
        cases Option.some.inj (read.symm.trans e)
      · exact yes
    · intro s m
      exact upper_atom.mpr fun _ i =>
        ⟨.inl (upper_atom.mp m i),load_one (upper_atom.mp m i)⟩

/-- Normalize one composite step on a supplied heap. Both arms of
the second command use the original policy, including if it admits
several offers on the same heap. -/
theorem veto_step (d t : Loc) (made : Program k)
    (contract : let A := fun b => Upper (Atom (fun h =>
      releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool b)))
      ∀ b, Triple (A b) k (Plus (A b) (A false))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let W := hsep (pt (.loc t) .unit) (pt z (.loc t))
    let log := keepDecision x y z
    ∀ h, hsep (releasable x y) W h →
      (k ;; log) h = (log ;; [cmd| choose(skip, *z := #false)]) h := by
  intro x y z W log h first
  let A := fun b (g : Heap Loc) => releasable x y g ∧ g.get q = some (.bool b)
  have shape {u} (j : hsep (releasable x y) W u) :
      hsep (hsep (releasable x y) (pt (.loc t) .unit)) (pt z (.loc t)) u := by
    rwa [hsep_assoc]
  obtain ⟨b,initial⟩ : ∃ b, hsep (A b) W h := by
    obtain ⟨g,f,cut,e,m,u⟩ := first
    rcases m with no|⟨w,yes⟩
    · exact ⟨false,g,f,cut,e,⟨.inl no,load_one no⟩,u⟩
    · exact ⟨true,g,f,cut,e,⟨.inr ⟨w,yes⟩,load_cell yes⟩,u⟩
  let send := logTo x y (load (val z))
  let finish := fun j => [cmd| free(*z) ;; *z := #(Value.bool j)]
  have normalize (v : Bool) {g} (m : hsep (A v) W g) :
      log g = (send ;; finish v) h := by
    obtain ⟨l,f,cut,rfl,⟨layout,flag⟩,u⟩ := m
    have read : load (val x) (l.join f) = some (.bool v) := Heap.join_owned flag
    have eq : send (l.join f) = send h := funext
      (log_forgets q r d t _ (shape ⟨l,f,cut,rfl,layout,u⟩) h (shape first))
    unfold log keepDecision
    rw [branch,read]
    cases v <;> exact congrArg (extend _) eq
  have start := normalize b initial
  have reset : (log ;; [cmd| *z := #false]) h = (send ;; finish false) h := by
    calc
      _ = ((send ;; finish b) ;; [cmd| *z := #false]) h :=
        congrArg (extend _) start
      _ = _ := by simp only [seq_assoc,finish,z,overwrite]
  have pass : (log ;; Cmd.skip) h = (send ;; finish b) h := by
    rw [← start]
    change (log h >>= pure) = _
    exact bind_pure _
  have step := frame (contract b) made W
  simp only [resource_plus,resource_upper_atom] at step
  rw [seq_either]
  funext a o
  obtain ⟨u,obs,parts⟩ := step.test a h (upper_atom.mpr (by rintro _ rfl; exact initial))
  obtain ⟨s,l,rfl,i,j⟩ := plus_iff.mp parts
  apply propext
  rw [either_eval,reset,pass]
  simp only [seq,extend_apply,Outcome.bind_mem,obs.safe,and_false,false_or]
  constructor
  · rintro ⟨g,p,v⟩
    rcases (obs.mem g).mp p with left|right
    · left; exact (normalize _ (upper_atom.mp i left) ▸ v : (send ;; finish b) h a o)
    · right; exact (normalize _ (upper_atom.mp j right) ▸ v : (send ;; finish false) h a o)
  · rintro (v|v)
    · obtain ⟨g,p⟩ := s.live
      refine ⟨g,(obs.mem _).mpr (.inl p),?_⟩
      rw [normalize _ (upper_atom.mp i p)]
      exact v
    · obtain ⟨g,p⟩ := l.live
      refine ⟨g,(obs.mem _).mpr (.inr p),?_⟩
      rw [normalize _ (upper_atom.mp j p)]
      exact v

/-- On any admitted request, including one that does not itself
return, the entire installed client with the extra library has the
same outcome as the original client with a late mark choice. This
is an equality at each policy, before any observer or further call. -/
theorem postpone_veto (d : Loc) {old : Value Loc} (made : Program c) (risk : Program k)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r)))))
    (contract : let A := fun b => Upper (Atom (fun h =>
      releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool b)))
      ∀ b, Triple (A b) k (Plus (A b) (A false)))
    {s} (input : Resource (pt (.loc d) old) P s) {h} (i : s.has h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    auditedLog x y z (c ;; k) h =
      (auditedLog x y z c ;; [cmd| choose(skip, *z := #false)]) h := by
  intro x y z
  let start := [cmd| *z := alloc(#())] ;; c
  let log := keepDecision x y z
  let mark := [cmd| choose(skip, *z := #false)]
  have called := (allocate_frame z old .unit P (.val _) (fun _ _ => rfl)).bind
    (frame check made _)
  rw [resource_upper_atom] at called
  have eq : (start ;; (k ;; log)) h = (start ;; (log ;; mark)) h := by
    apply same_suffix called _ input i
    rintro g ⟨l,f,cut,e,m,t,u⟩
    rw [hsep_comm] at u
    exact veto_step d t risk contract g ⟨l,f,cut,e,m,u⟩
  simpa only [auditedLog,start,log,mark,seq_assoc] using eq

/-- The program used on the right can itself be written without
a pointer literal, a private bit or a run-time binding. -/
theorem late_veto_source :
    Source (fun ι : Fin 1 → Loc => [cmd| choose(skip, *#(Value.loc (ι 0)) := #false)]) :=
  .either .skip (.store (.port 0) (.lit (.bool false)))

end Settlement
end
end CSL.Cmd
