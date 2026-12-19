import CSL.CommandControl

/-! A poll may finish now or return another waiting group. The groups
are kept at their actual policies, and we account for every finite
number of retries. No bound on the time to finish is imposed. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {e : Expr Loc} {c : Cmd Loc}

/-- Keep normal completions after exactly n body steps. A fault
before reaching that depth is retained, possibly at several depths. -/
private def finishAt (e : Expr Loc) (c : Cmd Loc) : Nat → Cmd Loc
  | 0 => branch e diverge Cmd.skip
  | n+1 => branch e (c ;; finishAt e c n) diverge

private theorem in_loop (n : Nat) : Below (finishAt e c n) (loop e c) := by
  have bot (k : Cmd Loc) : Below diverge k := fun _ _ _ b => False.elim b
  induction n with
  | zero =>
    rw [finishAt,loop_unfold]
    exact branch_mono (bot _) (Below.refl _) e
  | succ n ih =>
    rw [finishAt,loop_unfold]
    exact branch_mono ((Below.refl c).seq ih) (bot _) e

/-- This equality is at a fixed policy and includes invalid tests,
faults in the body and an empty outcome. -/
private theorem by_round (e : Expr Loc) (c : Cmd Loc) :
    loop e c = choice (finishAt e c) := by
  have cover : Below (loop e c) (choice (finishAt e c)) := by
    apply loop_least
    intro h a z m
    by_cases yes : e h = some (.bool true)
    · rw [branch,yes] at m
      change (c ;; choice (finishAt e c)) h a z at m
      rw [seq,extend_apply,Outcome.bind_mem] at m
      rcases m with bad | ⟨g,i,n,u⟩
      · refine ⟨1,?_⟩
        rw [finishAt,branch,yes]
        exact .inl bad
      · refine ⟨n+1,?_⟩
        rw [finishAt,branch,yes]
        exact .inr ⟨g,i,u⟩
    · refine ⟨0,?_⟩
      rw [finishAt]
      by_cases no : e h = some (.bool false)
      · rw [branch,no]
        rw [branch,no] at m
        exact m
      · have bad (b : Bool) : e h ≠ some (.bool b) := by cases b <;> assumption
        exact (branch_fault bad ..).mpr ((branch_fault bad ..).mp m)
  funext h a z
  exact propext ⟨cover h a z,by rintro ⟨n,m⟩; exact in_loop n h a z m⟩

/-- Every step makes a real exit contribution and a real retry
contribution. A different round may be supplied by different inputs.
No closure of the postconditions under unions is assumed. -/
theorem loop_rounds (P Q : Nat → HCtx Loc)
    (waiting : ∀ i, P i ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))))
    (done : ∀ i, Q i ⊢ᶜ Upper (Atom (fun h => e h = some (.bool false))))
    (round : ∀ i, Triple (P i) c (Plus (Q i) (P (i+1)))) :
    Triple (P 0) (loop e c) (SumOf Q) := by
  have one (n i : Nat) : Triple (Plus (Q i) (P (i+1))) (finishAt e c n) (Q (i+n)) := by
    induction n generalizing i with
    | zero =>
      rw [finishAt,Nat.add_zero]
      have keep : Triple (Plus (P (i+1)) (Q i)) (branch e diverge Cmd.skip) (Q i) := by
        apply no_exit_sum _ (branch_no (done i) (skip_spec _))
        intro s t h j a z
        rw [branch,upper_atom.mp (waiting _ t) j]
        exact id
      apply keep.strengthen
      intro r u
      obtain ⟨s,t,rfl,x,y⟩ := plus_iff.mp u
      exact plus_iff.mpr ⟨t,s,Group.ext (fun _ => or_comm),y,x⟩
    | succ n ih =>
      rw [finishAt,show i+(n+1) = (i+1)+n by omega]
      apply no_exit_sum _ (branch_yes (waiting _) ((round _).bind (ih (i+1))))
      intro s t h j a z
      rw [branch,upper_atom.mp (done _ t) j]
      exact id
  refine loop_more (waiting 0) (round 0) ?_
  rw [by_round]
  exact Triple.choice (fun n => by simpa only [Nat.zero_add] using one n 0)

end
end CSL.Cmd
