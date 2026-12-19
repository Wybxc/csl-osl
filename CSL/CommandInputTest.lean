import CSL.CommandControl
import CSL.CommandSource
import CSL.CommandSyntax

/-! Recovering contracts for individual classes from one deployed
test. The classes can have joint assertions and silent members. -/
namespace CSL.Cmd
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {c : Cmd Loc}

/-- The whole test suite can be more restrictive than an input sum.
Each admissible class must extend to a suite without changing that
class. Neither unique decompositions nor product outputs are needed. -/
theorem input_cover_iff [Nonempty I] {P Q : I → HCtx Loc} {D : HCtx Loc}
    (parts : D ⊢ᶜ SumOf P)
    (complete : ∀ i r, P i r → ∃ u : I → Group (Heap Loc),
      u i = r ∧ (∀ j, P j (u j)) ∧ D (Group.merge u))
    (noCross : ∀ i r, P i r → ∀ j s, Q j s → ∀ a h g,
      r.has h → c h a (some g) → s.has g → i = j) :
    Triple D c (SumOf Q) ↔ ∀ i, Triple (P i) c (Q i) := by
  classical
  refine ⟨?_,fun calls => (Triple.sumOf calls).strengthen parts⟩
  rintro all i X ⟨r,obs,p⟩
  obtain ⟨u,stay,ok,suite⟩ := complete i r p
  let Y (j : I) : Collect Loc (Heap Loc) := if j = i then X else spread (u j)
  have rows (j) : Sees (Y j) (u j) ∧ P j (u j) := by
    by_cases e : j = i
    · subst j
      simpa [Y,stay] using (And.intro obs p)
    · simpa [Y,e] using (And.intro (spread_sees (Loc := Loc) (u j)) (ok j))
  have same : Y i = X := ite_eq_left rfl
  let T : Collect Loc (Heap Loc) := fun a z => ∃ j, Y j a z
  have input : Sees T (Group.merge u) := by
    constructor
    · rintro ⟨a,j,t⟩
      exact (rows j).1.safe ⟨a,t⟩
    · intro h
      constructor
      · rintro ⟨a,j,t⟩
        exact ⟨j,seen (rows j).1 t⟩
      · rintro ⟨j,m⟩
        obtain ⟨a,t⟩ := origin (rows j).1 m
        exact ⟨a,j,t⟩
  obtain ⟨_,out,v,rfl,post⟩ := all.run input suite
  have lift {a h} (m : X a (some h)) : T a (some h) := ⟨i,same.symm ▸ m⟩
  refine ⟨v i,sees_extend obs (fun _ _ m => step_safe out (lift m)) ?_,post i⟩
  intro g
  constructor
  · intro k
    obtain ⟨a,h,⟨j,t⟩,w⟩ := (exit_iff out g).mp ⟨i,k⟩
    have e := noCross j _ (rows j).2 i _ (post i) a h g (seen (rows j).1 t) w k
    subst j
    exact ⟨a,h,same ▸ t,w⟩
  · rintro ⟨a,h,m,w⟩
    obtain ⟨j,k⟩ := (exit_iff out g).mpr ⟨a,h,lift m,w⟩
    have e := noCross i _ p j _ (post j) a h g (seen obs m) w k
    exact e.symm ▸ k

/-- A converse to Input Sum. No normal result from an input class
can belong to a different promised output class. This is a
condition on possible exits only, with no progress hypothesis.
Every other input class must be available to complete a test. -/
theorem input_sum_iff [Nonempty I] {P Q : I → HCtx Loc}
    (ready : ∀ i, ∃ r, P i r)
    (noCross : ∀ i r, P i r → ∀ j s, Q j s → ∀ a h g,
      r.has h → c h a (some g) → s.has g → i = j) :
    Triple (SumOf P) c (SumOf Q) ↔ ∀ i, Triple (P i) c (Q i) := by
  classical
  apply input_cover_iff (fun _ m => m) _ noCross
  intro i r p
  obtain ⟨s,ok⟩ := Classical.axiomOfChoice ready
  let u (j : I) := if j = i then r else s j
  have rows (j) : P j (u j) := by
    by_cases e : j = i
    · subst j; simpa [u] using p
    · simpa [u,e] using (ok j)
  exact ⟨u,ite_eq_left rfl,rows,u,rfl,rows⟩

/-- The error marker is the unit value. A missing output cell faults. -/
private def verifyMark (z : Value Loc) (b : Bool) : Cmd Loc :=
  [cmd| if: *z == #(Value.bool b) then skip else *z := #()]

/-- Read the classifier before invoking the client. There is no saved
value or extra allocation. On a correct execution the final test is skip. -/
def checkDecision (e : Expr Loc) (z : Value Loc) (c : Cmd Loc) : Cmd Loc :=
  branch e (c ;; verifyMark z true) (c ;; verifyMark z false)

theorem checkDecision_source {n : Nat} {E : (Fin n → Loc) → Expr Loc}
    {code : (Fin n → Loc) → Cmd Loc} (read : Operand E) (d : Fin n) (body : Source code) :
    Source (fun ι => checkDecision (E ι) (.loc (ι d)) (code ι)) := by
  have mark (b) : Source (fun ι : Fin n → Loc => verifyMark (.loc (ι d)) b) :=
    .branch (.equal (.load (.port d)) (.lit (.bool b))) .skip (.store (.port d) (.lit .unit))
  exact .branch read (.seq body (mark true)) (.seq body (mark false))

private theorem on_class {e : Expr Loc} {h : Heap Loc} {b : Bool}
    (read : e h = some (.bool b)) (z : Value Loc) (c : Cmd Loc) :
    checkDecision e z c h = (c ;; verifyMark z b) h := by
  rw [checkDecision,branch,read]
  cases b <;> rfl

private theorem on_match {d : Loc} {b : Bool} {h : Heap Loc}
    (read : h.get d = some (.bool b)) : verifyMark (.loc d) b h = Cmd.skip h := by
  simp [verifyMark,branch,equal,load,val,read]

private theorem on_mismatch {d : Loc} {b : Bool} {h : Heap Loc}
    (different : h.get d ≠ some (.bool b)) (a : Allocator Loc) :
    (∀ z, verifyMark (.loc d) b h a z ↔ z = none) ∨
      (∀ z, verifyMark (.loc d) b h a z ↔ z = some (h.put d (some .unit))) := by
  cases m : h.get d with
  | none => left; simp [verifyMark,branch,equal,load,val,m]
  | some v =>
    have ne : v ≠ .bool b := fun e => different (m.trans (congrArg some e))
    right
    simp [verifyMark,branch,equal,load,val,m,ne,store,slot]

private theorem mark_recovers {d : Loc} {b j : Bool} {g h : Heap Loc} {a : Allocator Loc}
    (run : verifyMark (.loc d) b h a (some g)) (mark : g.get d = some (.bool j)) :
    h = g ∧ b = j := by
  by_cases e : h.get d = some (.bool b)
  · rw [on_match e] at run
    have eq := Option.some.inj (show some g = some h from run)
    subst g
    exact ⟨rfl,Value.bool.inj (Option.some.inj (e.symm.trans mark))⟩
  rcases on_mismatch e a with fault|write
  · cases (fault _).mp run
  · have eq := Option.some.inj ((write _).mp run)
    simp [eq] at mark


/-- For an accepted class the test does not change even the
policy-indexed outcome. There is no individual progress assumption. -/
theorem checkDecision_eq {d : Loc} {b : Bool} {e : Expr Loc} {P Q : HCtx Loc}
    (classify : P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool b))))
    (result : Q ⊢ᶜ Upper (Atom (fun h => h.get d = some (.bool b))))
    (test : Triple P (checkDecision e (.loc d) c) Q) :
    ∀ ⦃s⦄, P s → ∀ ⦃h⦄, s.has h → checkDecision e (.loc d) c h = c h := by
  intro s p h i
  have eq := on_class (upper_atom.mp (classify p) i) (.loc d) c
  rw [eq]
  obtain ⟨v,obs,q⟩ := test.run (spread_sees _) p
  funext a z
  have start : spread s a (some h) := ⟨h,i,rfl⟩
  have safe := step_safe obs start
  rw [eq] at safe
  have read {g} (m : c h a (some g)) : g.get d = some (.bool b) := by
    apply Classical.byContradiction
    intro different
    rcases on_mismatch different a with fault|write
    · exact safe (seq_fault.mpr (.inr ⟨g,m,(fault _).mpr rfl⟩))
    have hit : v.has (g.put d (some .unit)) := by
      apply (exit_iff obs _).mpr
      exact ⟨a,h,start,by rw [eq]; exact seq_normal.mpr ⟨g,m,(write _).mpr rfl⟩⟩
    simpa using (upper_atom.mp (result q) hit)
  apply propext
  cases z with
  | none => exact ⟨fun t => (safe t).elim,fun t => (safe (seq_fault.mpr (.inl t))).elim⟩
  | some g =>
    rw [seq_normal]
    constructor
    · rintro ⟨j,m,w⟩
      rw [on_match (read m)] at w
      exact (Option.some.inj (show some g = some j from w)).symm ▸ m
    · intro m
      exact ⟨g,m,by rw [on_match (read m)]; rfl⟩

/-- One test recovers two contracts, including the complete postcondition
of each class. The decision can be correlated with arbitrary other cells.
A missing decision class cannot be concealed by progress of the other. -/
theorem checkDecision_iff {d : Loc} {e : Expr Loc} {P Q : Bool → HCtx Loc}
    (ready : ∀ b, ∃ s, P b s)
    (classify : ∀ b, P b ⊢ᶜ Upper (Atom (fun h => e h = some (.bool b))))
    (result : ∀ b, Q b ⊢ᶜ Upper (Atom (fun h => h.get d = some (.bool b)))) :
    Triple (Plus (P true) (P false)) (checkDecision e (.loc d) c)
      (Plus (Q true) (Q false)) ↔ ∀ b, Triple (P b) c (Q b) := by
  have split (A : Bool → HCtx Loc) : Plus (A true) (A false) = SumOf A := by
    unfold Plus
    congr 1
    funext i
    cases i <;> rfl
  rw [split P,split Q]
  refine (input_sum_iff ready ?_).trans ?_
  · intro i r p j s q a h g m run k
    rw [on_class (upper_atom.mp (classify i p) m)] at run
    obtain ⟨_,_,endStep⟩ := seq_normal.mp run
    exact (mark_recovers endStep (upper_atom.mp (result j q) k)).2
  · constructor
    · intro tests b
      exact (tests b).congr (checkDecision_eq (classify b) (result b) (tests b))
    · intro calls b
      have keep : Triple (Q b) (verifyMark (.loc d) b) (Q b) :=
        (skip_spec _).congr (fun _ m _ k => (on_match (upper_atom.mp (result b m) k)).symm)
      apply ((calls b).bind keep).congr
      exact fun _ m _ i => (on_class (upper_atom.mp (classify b m) i) _ _).symm

end
end CSL.Cmd
