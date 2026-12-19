import CSL.CommandRules

/-! Read-only tests are evaluated on entry to each iteration. The
loop rules use predicates of groups and the actual indexed executions. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c k : Cmd Loc} {e : Expr Loc}
  {P Q I : HCtx Loc}

theorem skip_spec (P : HCtx Loc) : Triple P skip P := by
  intro X h
  have eq : extend skip X = X := by
    funext a z
    rw [extend_apply]
    change (X a >>= pure) z = X a z
    rw [bind_pure]
  rwa [eq]

theorem branch_yes (test : P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))))
    (t : Triple P c Q) : Triple P (branch e c k) Q := by
  apply t.congr
  intro _ p _ m
  rw [branch,upper_atom.mp (test p) m]

theorem branch_no (test : P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool false))))
    (t : Triple P k Q) : Triple P (branch e c k) Q := by
  apply t.congr
  intro _ p _ m
  rw [branch,upper_atom.mp (test p) m]

theorem branch_fault {h : Heap Loc} (invalid : ∀ b, e h ≠ some (.bool b))
    (c k : Cmd Loc) (a : Allocator Loc) (z) : branch e c k h a z ↔ z = none := by
  cases t : e h with
  | none => simp [branch,t]
  | some v =>
    cases v with
    | bool b => exact (invalid b t).elim
    | _ => simp [branch,t]

private theorem branch_other {h : Heap Loc} (t : e h ≠ some (.bool true))
    (c k f : Cmd Loc) : branch e c f h = branch e k f h := by
  funext a z
  cases v : e h with
  | none => simp [branch,v]
  | some w =>
    cases w with
    | bool b =>
      cases b
      · simp [branch,v]
      · contradiction
    | _ => simp [branch,v]

/-- The right operand of the sequence is needed only in the true case. -/
private theorem body_mono {g : Cmd Loc} (le : Below g k) :
    Below (branch e (c ;; g) skip) (branch e (c ;; k) skip) := by
  intro h a z
  by_cases t : e h = some (.bool true)
  · rw [branch,branch,t]
    exact (Below.refl c).seq le h a z
  · rw [branch_other t (c ;; g) (c ;; k)]
    exact id

theorem loop_unfold (e : Expr Loc) (c : Cmd Loc) :
    loop e c = branch e (c ;; loop e c) skip := by
  funext h a z
  apply propext
  have unroll : loop e c h a z ↔ ∃ n, branch e (c ;; approx e c n) skip h a z := by
    constructor
    · rintro ⟨_|n,t⟩
      · exact False.elim t
      · exact ⟨n,t⟩
    · rintro ⟨n,t⟩; exact ⟨n+1,t⟩
  rw [unroll]
  by_cases t : e h = some (.bool true)
  · simp only [branch,t,seq,extend_apply,Outcome.bind_mem]
    constructor
    · rintro ⟨n,bad|⟨g,m,u⟩⟩
      · exact .inl bad
      · exact .inr ⟨g,m,n,u⟩
    · rintro (bad|⟨g,m,n,u⟩)
      · exact ⟨0,.inl bad⟩
      · exact ⟨n,.inr ⟨g,m,u⟩⟩
  · constructor
    · rintro ⟨n,m⟩
      rwa [branch_other t _ (c ;; approx e c n)]
    · intro m
      exact ⟨0,by rwa [branch_other t _ (c ;; loop e c)]⟩

theorem loop_least (pre : Below (branch e (c ;; k) skip) k) : Below (loop e c) k := by
  have bound (n) : Below (approx e c n) k := by
    induction n with
    | zero => exact fun _ _ _ u => False.elim u
    | succ _ ih => exact fun h a z u => pre h a z (body_mono ih h a z u)
  rintro h a z ⟨n,u⟩
  exact bound n h a z u

theorem loop_done (test : P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool false))))
    (c : Cmd Loc) : Triple P (loop e c) P := by
  rw [loop_unfold]
  exact branch_no test (skip_spec P)

theorem loop_more {W : HCtx Loc}
    (test : P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))))
    (body : Triple P c W) (next : Triple W (loop e c) Q) : Triple P (loop e c) Q := by
  rw [loop_unfold]
  exact branch_yes test (body.bind next)

/-- A group invariant of the body, with the test always true, supplies
no exits and no faults. Restrict the actual executions at each step. -/
theorem loop_no_exit
    (test : I ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))))
    (body : Triple I c I) {X : Collect Loc (Heap Loc)} {s : Group (Heap Loc)}
    (m : Sees X s) (i : I s) {a h} (t : X a (some h)) (z) : ¬ loop e c h a z := by
  rintro ⟨n,u⟩
  induction n generalizing s X h with
  | zero => exact u
  | succ n ih =>
    obtain ⟨r,out,k⟩ := body.run m i
    have guard := upper_atom.mp (test i) (seen m t)
    rw [approx,branch,guard] at u
    change (c ;; approx e c n) h a z at u
    rw [seq,extend_apply,Outcome.bind_mem] at u
    rcases u with ⟨_,bad⟩ | ⟨g,run,next⟩
    · exact step_safe out t bad
    · exact ih out k (step.mpr ⟨h,t,run⟩) next

/-- The live part provides progress. The invariant part need not
terminate and contributes nothing to the postcondition. -/
theorem loop_invariant_sum
    (test : I ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))))
    (body : Triple I c I) (live : Triple P (loop e c) Q) :
    Triple (Plus I P) (loop e c) Q := by
  rintro X ⟨r,m,u⟩
  obtain ⟨s,t,rfl,i,p⟩ := plus_iff.mp u
  have left := restrict_sees m (show s ≤ s.union t from fun _ x => .inl x)
  have right := restrict_sees m (show t ≤ s.union t from fun _ x => .inr x)
  obtain ⟨v,h,q⟩ := live.run right p
  refine ⟨v,sees_extend m ?_ ?_,q⟩
  · intro a x j
    rcases seen m j with l|g
    · exact loop_no_exit test body left i ((restrict_mem ..).mpr ⟨j,l⟩) _
    · exact step_safe h ((restrict_mem ..).mpr ⟨j,g⟩)
  · intro y
    rw [exit_iff h]
    constructor
    · rintro ⟨a,x,j,b⟩
      exact ⟨a,x,restrict_sub _ _ j,b⟩
    · rintro ⟨a,x,j,b⟩
      rcases seen m j with l|g
      · exact (loop_no_exit test body left i ((restrict_mem ..).mpr ⟨j,l⟩) _ b).elim
      · exact ⟨a,x,(restrict_mem ..).mpr ⟨j,g⟩,b⟩

end
end CSL.Cmd
