import CSL.FrameRules
import CSL.SameInput
import CSL.Schedule

/-! Batches with different pointers and counts can be run side by side
in the collecting semantics. Receipts are private to the call. -/
namespace CSL.Schedule
open HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {job : Var → Expr Loc}

/-- The public result type allows many cells, one per row. -/
theorem batches
    (service : ∀ i : Nat, [csl| y : (v. v = .int i ∧ emp) ⊢ {job y} : Upper (_. emp)]) :
    [csl| x : Upper (v. ∃ n, v ↦ .int (n : Nat)) ⊢ {run job x} :
      Upper (v. v = .unit ∧ ∃ p, p ↦ .int (-1))] := by
  apply Triple.rows
  rintro ⟨v,h⟩ ⟨n,p,e,a⟩
  change v = .loc p at e
  change h = _ at a
  subst v h
  have one := contract (job := job) (.loc p) n (fun i _ => service i)
  rw [atom_cell,unit_cell] at one
  exact one.eachOut ⟨rfl,.loc p,p,rfl,rfl⟩

/-- The job need not be independent. There is no single fixed pointer
in the public type or even a uniform bound on the batch sizes. -/
theorem independent
    (service : ∀ i : Nat, [csl| y : (v. v = .int i ∧ emp) ⊢ {job y} : Upper (_. emp)])
    (R : HCtx Loc) :
    [csl| x : Sep (Upper (v. ∃ n, v ↦ .int (n : Nat))) R ⊢ {run job x} :
      Sep (Upper (v. v = .unit ∧ ∃ p, p ↦ .int (-1))) R] := by
  have unique (i : Nat) (p : Value Loc) (f g : Heap Loc)
      (a : pt p (.int i) f) (b : pt p (.int i) g) : f = g := by
    obtain ⟨q,rfl⟩ := pt_address a
    rw [pt_loc] at a b
    exact a.trans b.symm
  apply ((batches service).independent_iff_fixed
    (F := fun (i : Nat) p => pt p (.int i)) (fromInput_prog _) unique).mpr _ R
  exact fun n p => ⟨_,contract (job := job) p n (fun i _ => service i),tight_atom _⟩

/-- Either acknowledge the original number or return the identity of a
retired temporary cell. The latter gives no permission to dereference. -/
def issue (x : Var) : Expr Loc :=
  choose (var x) [heap| let: q := ref x in Free q ;; q]

theorem issue_eval (x : Row Loc) (a : Allocator Loc) (z) :
    fromInput issue x a z ↔
      z = some x ∨ ∃ q, a.offers x.2 q ∧ z = some (.loc q,x.2) := by
  unfold issue
  rw [fromInput_choose,either_eval]
  refine or_congr Iff.rfl ?_
  change (Raw.letIn (Raw.ref (Raw.val x.1)) fun q =>
    Raw.letIn (Raw.release (Raw.val q)) fun _ => Raw.val q).run x a z ↔ _
  simp only [Raw.let_run,Raw.ref_val,Raw.free_val]
  exact alloc_free_eval x.1 id x a z

theorem service (i : Nat) :
    [csl| y : (v. v = .int i ∧ emp) ⊢ {issue (Loc := Loc) y} :
      Both (Upper (_. emp)) (Lower (v. v = .int i ∧ emp))] := by
  rw [atom_emp]
  apply Triple.both
  · rw [← upper_atRow]
    apply Triple.each
    intro x h a
    change x = (.int i,Heap.emp) at h
    subst x
    simp only [issue_eval]
    refine ⟨by rintro (e|⟨_,_,e⟩) <;> contradiction,⟨_,.inl rfl⟩,?_⟩
    rintro y (e|⟨_,_,e⟩) <;> cases Option.some.inj e <;> rfl
  · apply lower_point_iff.mpr
    intro a
    simp only [issue_eval]
    exact ⟨by rintro (e|⟨_,_,e⟩) <;> contradiction,.inl trivial⟩

/-- The acknowledgement can be paired with every background. -/
theorem common (i : Nat) (R : HCtx Loc) :
    [csl| y : Sep (v. v = .int i ∧ emp) R ⊢ {issue (Loc := Loc) y} :
      Lower (Sep (v. v = .int i ∧ emp) R)] :=
  (common_atom_iff (fromInput_prog issue) _).mpr ((service i).weaken (fun _ a => a.2)) R

/-- The complete output of the very same job cannot be framed this way. -/
theorem issue_dependent (i : Nat) :
    ¬ ∀ R : HCtx Loc,
      [csl| y : Sep (v. v = .int i ∧ emp) R ⊢ {issue (Loc := Loc) y} : Sep (Upper (_. emp)) R] := by
  intro all
  have t : [csl| y : (v. v = .int i ∧ emp) ⊢ {issue (Loc := Loc) y} : Upper (_. emp)] :=
    (service i).weaken (fun _ m => m.1)
  rw [atom_emp,← upper_atRow] at t
  obtain ⟨p,_⟩ := InfiniteLoc.fresh ([] : List Loc)
  obtain ⟨q,d⟩ := InfiniteLoc.fresh [p]
  have ne : q ≠ p := by simpa using d
  have eq := (t.independent_iff_rows (fromInput_prog _)).mp
    (fun R => by
      have h := all R
      rw [atom_emp,← upper_atRow] at h
      exact h)
    (.int i,Heap.emp) rfl (prefer fun _ => p) (prefer fun _ => q)
  have see : fromInput issue (.int i,Heap.emp) (prefer fun _ => p) (some (.loc p,Heap.emp)) := by
    rw [issue_eval]; exact .inr ⟨p,by simp [prefer],rfl⟩
  rw [eq,issue_eval] at see
  simp [prefer,Ne.symm ne] at see

/-- The direct implementation also satisfies the very same caller contract. -/
theorem direct (R : HCtx Loc) :
    [csl| x : Sep (Upper (v. ∃ n, v ↦ .int (n : Nat))) R ⊢
      {run var x} : Sep (Upper (v. v = .unit ∧ ∃ p, p ↦ .int (-1))) R] := by
  apply independent
  intro i
  apply (Triple.identity _).weaken
  exact fun _ h => upper_atom.mpr (fun x m => ((h x).mp m).2)

/-- Discarding the receipt gives the full result back to the caller,
even on an unbounded group of batches. -/
theorem isolated (R : HCtx Loc) :
    [csl| x : Sep (Upper (v. ∃ n, v ↦ .int (n : Nat))) R ⊢
      {run issue x} : Sep (Upper (v. v = .unit ∧ ∃ p, p ↦ .int (-1))) R] :=
  independent (job := issue) (fun i => (service i).weaken (fun _ m => m.1)) R

end
end CSL.Schedule
