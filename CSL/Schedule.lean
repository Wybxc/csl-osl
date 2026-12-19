import CSL.JudgmentCases

/-! The guard takes work from a counter. A successful test leaves
the next job number in the cell. The job may return any receipt. -/
namespace CSL.Schedule
open HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

def claim (p : Var) : Expr Loc :=
  [heap| let: n := !p in p <- (n - #1) ;; #0 < n]

def run (job : Var → Expr Loc) (p : Var) : Expr Loc :=
  [heap| while: {claim p} do {invoke job [heap| !p]}]

/-- After a failed test the cell contains -1, not the last job number. -/
theorem claim_at (p : Value Loc) (i : Int) :
    [csl| x : (v. v = p ∧ p ↦ .int i) ⊢ {claim x} :
      (v. v = .bool (decide (0 < i)) ∧ p ↦ .int (i-1))] := by
  have dec : [csl| (x,n) : (v. v = .pair p (.int i) ∧ p ↦ .int i)
      ⊢ x <- (n - #1) ;; #0 < n :
      (v. v = .bool (decide (0 < i)) ∧ p ↦ .int (i-1))] := by
    apply ((Triple.write p (.int i) (.int (i-1)) (.pair p (.int i))).bind
      (Triple.retAt .unit (pt p (.int (i-1))) (fun _ => .bool (decide (0 < i))))).congr
    intro r a x m
    obtain ⟨h,_⟩ := (a x).mp m
    rcases x with ⟨v,g⟩; change v = _ at h; subst v
    simp only [fromInput,input,letIn,bindAt,project,var,Raw.project_pair,Raw.let_val,
      ite_true,Bool.false_eq_true,ite_false,Nat.zero_ne_one,thenDo,store,int,cmp,arith]
    change _ = (Raw.letIn
      (Raw.store (Raw.val p) (Raw.intOp (fun a b => .int (a-b))
        (Raw.val (.int i)) (Raw.val (.int 1)))) (fun _ =>
        Raw.intOp (fun a b => .bool (decide (a < b))) (Raw.val (.int 0)) (Raw.val (.int i)))).run _
    simp only [Raw.intOp_int,Raw.seq_run,Raw.store_val]
    rfl
  exact (read_at p (.int i)).bindPair dec

/-- Discard the job's reply before applying ordinary frame. No condition
on the set of reply values is used. -/
theorem return_input {job : Var → Expr Loc} {i : Value Loc}
    (t : [csl| y : (v. v = i ∧ emp) ⊢ {job y} : Upper (_. emp)])
    (p : Value Loc) (f : Heap Loc) :
    Triple (AtRow (i,f)) (fromInput job ;; constVal p) (AtRow (p,f)) := by
  have drop : Triple (Upper (Atom (Loc := Loc) fun _ => emp)) (constVal p) (AtRow (p,.emp)) := by
    apply Triple.ret
    intro r a y
    constructor
    · rintro ⟨x,m,rfl⟩
      have h : x.2 = Heap.emp := upper_atom.mp a m
      exact Prod.ext rfl h
    · intro h
      obtain ⟨x,m⟩ := r.live
      exact ⟨x,m,h.trans (Prod.ext rfl (upper_atom.mp a m).symm)⟩
  rw [atom_emp] at t
  have framed := (t.bind drop).frame_row
    ((fromInput_prog _).seq (.constVal p)) (Heap.emp_disj f)
  simpa only [attach,Heap.emp_join] using framed

/-- One use of the library at the *new* counter value. -/
theorem run_one {job : Var → Expr Loc} (p : Value Loc) (i : Nat)
    (t : [csl| y : (v. v = .int i ∧ emp) ⊢ {job y} : Upper (_. emp)]) :
    [csl| x : (v. v = p ∧ p ↦ .int i) ⊢ {invoke job [heap| !x]} ;; x :
      (v. v = p ∧ p ↦ .int i)] := by
  apply Triple.of_pt
  rintro q rfl
  rw [atom_cell]
  have take := Triple.read (.loc q) (.int i) (.loc q)
  rw [atom_cell,atom_cell] at take
  apply (take.bind (return_input t _ _)).congr
  intro r a x m
  have e : x = _ := (a x).mp m
  subst x
  change _ = ((Raw.load (Raw.val (.loc q))).run ;; fromInput job ;;
    constVal (.loc q)) _
  rw [Raw.load_val,seq_assoc]

/-- A countdown hands each successful claim to a body which restores
the pointer and the remaining work. The test includes the last write. -/
theorem countdown {body : Var → Expr Loc} (p : Value Loc) (n : Nat)
    (work : ∀ i : Nat, i < n →
      [csl| x : (v. v = p ∧ p ↦ .int i) ⊢ {body x} ;; x : (v. v = p ∧ p ↦ .int i)]) :
    [csl| x : (v. v = p ∧ p ↦ .int n) ⊢ while: {claim x} do {body x} :
      UnitAtom (pt p (.int (-1)))] := by
  apply Triple.whileAt n (I := fun j => pt p (.int j)) (J := fun j => pt p (.int j))
    (test := claim) (body := body)
  · exact claim_at p 0
  · intro i _
    have k := claim_at p (i+1)
    have pos : decide (0 < (i:Int)+1) = true := by simp
    have sub : (i:Int)+1-1 = i := by omega
    rw [pos,sub] at k
    exact k
  · exact work

/-- The work routine can allocate, release and vary its reply. The
caller requires only empty final heaps and ordinary group validity. -/
theorem contract {job : Var → Expr Loc}
    (p : Value Loc) (n : Nat)
    (service : ∀ i : Nat, i < n → [csl| y : (v. v = .int i ∧ emp) ⊢ {job y} : Upper (_. emp)]) :
    [csl| x : (v. v = p ∧ p ↦ .int n) ⊢ {run job x} : UnitAtom (pt p (.int (-1)))] :=
  countdown (body := fun x => invoke job [heap| !x])
    p n (fun i lt => run_one p i (service i lt))

/-- Two alternatives at the same pointer. The positive branch reads
the decremented counter. The zero branch returns a stop code. -/
theorem decision (p : Value Loc) :
    [csl| x : Plus (v. v = p ∧ p ↦ .int 1) (v. v = p ∧ p ↦ .int 0)
      ⊢ if: {claim x} then !x else #(-1) :
      Plus (v. v = .int 0 ∧ p ↦ .int 0) (v. v = .int (-1) ∧ p ↦ .int (-1))] := by
  apply Triple.plus
  · apply Triple.ifAt (b := true) (G := pt p (.int 0)) (claim_at p 1)
    apply (Triple.read p (.int 0) p).congr
    intro r a x m
    have h : x.1 = p := ((a x).mp m).1
    change _ = (Raw.load (Raw.val x.1)).run x
    rw [Raw.load_val,h]
  · apply Triple.ifAt (b := false) (G := pt p (.int (-1))) (claim_at p 0)
    exact Triple.retAt p (pt p (.int (-1))) (fun _ => .int (-1))

/-- A zero-length batch needs no job contract, even for a faulting job. -/
theorem empty (p : Value Loc) :
    [csl| x : (v. v = p ∧ p ↦ .int 0) ⊢ {run (fun _ => fault) x} :
      UnitAtom (pt p (.int (-1)))] :=
  contract p 0 (fun _ lt => (Nat.not_lt_zero _ lt).elim)

end
end CSL.Schedule
