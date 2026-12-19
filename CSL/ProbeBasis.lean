import CSL.JointTests

/-! How many ordinary public tests must be fixed before the reference set
is known? A family indexed by subsets of the naturals suffices. For finite
reference sets the finite subsets alone work, without a bound fixed in
advance on the size of the reference set. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {S : Collect Loc → Prop} {Y : Collect Loc}

/-- Test any specified subfamily simultaneously, with an identity
branch and the existing unit fallback. A single common reference
execution must reproduce the answers, including empty answers. -/
theorem joint_observations (u : Nat → Var → Expr Loc) :
    ∃ b : (Nat → Prop) → Var → Expr Loc, ∀ (D : Nat → Prop) (S : Collect Loc → Prop) Y,
      (∀ X, S X → ∃ r, Sees X r) →
      ((∀ Q, (∀ X, S X → Sat (observe (extend (fromInput (b D)) X)) Q) →
        Sat (observe (extend (fromInput (b D)) Y)) Q) ↔
       ((∀ i, D i → ∀ X, S X → ¬ observe (extend (fromInput (u i)) X) none) →
         ∃ X, S X ∧ observe X = observe Y ∧ ∀ i, D i →
           observe (extend (fromInput (u i)) X) = observe (extend (fromInput (u i)) Y))) := by
  let number (D : Nat → Prop) (i : Option {n // D n}) :=
    match i with | none => 0 | some j => j.val + 1
  let tests (D : Nat → Prop) (i : Option {n // D n}) : Var → Expr Loc :=
    match i with | none => var | some j => u j.val
  let b := fun D => survey (number D) (tests D)
  refine ⟨b,?_⟩
  intro D S Y legal
  have idX (M : Collect Loc) : extend (fromInput var) M = M :=
    show (M >>= pure) = M from bind_pure M
  have inj : ∀ i j, number D i = number D j → i = j := by
    rintro (_|i) (_|j) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (Subtype.ext (Nat.succ.inj h))
  constructor
  · intro keeps safe
    have valid : ∀ X, S X → Sat (observe (extend (fromInput (b D)) X)) (fun _ => True) := by
      apply survey_valid legal
      rintro (_|i) X m
      · obtain ⟨_,h⟩ := legal X m
        change ¬ observe (extend (fromInput var) X) none
        rw [idX]; exact h.safe
      · exact safe _ i.property X m
    have member : saturate (fun c => c = fromInput (b D)) S Y :=
      by rintro _ rfl; exact keeps
    obtain ⟨X,m,e⟩ := saturate_iff.mp member _ rfl valid
    obtain ⟨_,v,_⟩ := valid X m
    have all := survey_decode inj (tests D) v.safe e
    have h : observe (extend (fromInput var) X) = observe (extend (fromInput var) Y) := all none
    rw [idX,idX] at h
    exact ⟨X,m,h,fun i d => all (some ⟨i,d⟩)⟩
  · intro replay Q ok
    have safe (i) (d : D i) (X) (m : S X) : ¬ observe (extend (fromInput (u i)) X) none := by
      obtain ⟨_,h,_⟩ := ok X m
      exact fun bad => h.safe ((survey_fault (number D) (tests D) X).mpr
        (.inr ⟨some ⟨i,d⟩,bad⟩))
    obtain ⟨X,m,base,all⟩ := replay safe
    have eq : observe (extend (fromInput (b D)) X) = observe (extend (fromInput (b D)) Y) := by
      apply survey_congr _ _ base
      rintro (_|i)
      · change observe (extend (fromInput var) X) = observe (extend (fromInput var) Y)
        rw [idX,idX]; exact base
      · exact all _ i.property
    rw [← eq]; exact ok X m

/-- Keep all the coordinates safe on the reference set. This is an
exact reduction to the countable basis, preserving the common witness. -/
theorem basis_replay_iff {u : Nat → Var → Expr Loc}
    (basis : ∀ (k : Var → Expr Loc) x a z, fromInput k x a z ↔
      ∃ i, Below (fromInput (u i)) (fromInput k) ∧ fromInput (u i) x a z)
    (legal : ∀ X, S X → ∃ r, Sees X r) :
    saturate (fun c => ∃ k : Var → Expr Loc, c = fromInput k) S Y ↔
      ∃ X, S X ∧ observe X = observe Y ∧ ∀ i,
        (∀ Z, S Z → ¬ observe (extend (fromInput (u i)) Z) none) →
          observe (extend (fromInput (u i)) X) = observe (extend (fromInput (u i)) Y) := by
  rw [joint_replay_iff legal]
  have idX (M : Collect Loc) : extend (fromInput var) M = M :=
    show (M >>= pure) = M from bind_pure M
  constructor
  · rintro ⟨X,m,eq⟩
    have same := eq var (by
      intro Z t; obtain ⟨_,v⟩ := legal Z t; rw [idX]; exact v.safe)
    rw [idX,idX] at same
    exact ⟨X,m,same,fun i => eq (u i)⟩
  · rintro ⟨X,m,base,same⟩
    refine ⟨X,m,?_⟩
    intro k safe
    obtain ⟨_,h⟩ := legal X m
    have ok : ¬ observe Y none := by rw [← base]; exact h.safe
    funext z; apply propext
    rw [lift_basis (basis k) X h.safe,lift_basis (basis k) Y ok]
    apply exists_congr; intro i; apply and_congr_right; intro sub
    apply Iff.of_eq; apply congrFun; apply same
    intro M p bad
    obtain ⟨_,e⟩ := legal M p
    exact safe M p ((lift_basis (basis k) M e.safe none).mpr ⟨i,sub,bad⟩)


/-- The test family is fixed before S and Y. Its index is a subset of
the naturals, regardless of the cardinality of the address space. -/
theorem uniform_observations (Loc : Type) [InfiniteLoc Loc] :
    ∃ b : (Nat → Prop) → Var → Expr Loc, ∀ (S : Collect Loc → Prop) Y,
      (∀ X, S X → ∃ r, Sees X r) →
      (saturate (fun c => ∃ k : Var → Expr Loc, c = fromInput k) S Y ↔
        ∀ D Q, (∀ X, S X → Sat (observe (extend (fromInput (b D)) X)) Q) →
          Sat (observe (extend (fromInput (b D)) Y)) Q) := by
  obtain ⟨u,basis⟩ := unary_basis Loc
  obtain ⟨b,joint⟩ := joint_observations u
  refine ⟨b,fun S Y h => ⟨fun m d => m _ ⟨b d,rfl⟩,?_⟩⟩
  intro all
  let D := fun i => ∀ X, S X → ¬ observe (extend (fromInput (u i)) X) none
  exact (basis_replay_iff basis h).mpr ((joint D S Y h).mp (all D) (fun _ d => d))

/-- Enumerate all finite selections, without an effective enumeration
of either locations or source terms. -/
private theorem lists : ∃ l : Nat → List Nat, Function.Surjective l := by
  let op := fun (n : Nat) (xs _ _ : List Nat) => n :: xs
  obtain ⟨l,_,⟨i,h⟩,step⟩ := enumerate_closure (P := fun _ => True) [] [op]
    trivial (by intros; trivial)
  refine ⟨l,?_⟩
  intro xs
  induction xs with
  | nil => exact ⟨i,h⟩
  | cons n xs ih =>
    obtain ⟨j,rfl⟩ := ih
    exact step op List.mem_cons_self n j i i

/-- A single countable family, independent of the number of reference
executions. One separating coordinate per reference execution suffices
to exhibit failure of a common match. -/
theorem finite_references (Loc : Type) [InfiniteLoc Loc] :
    ∃ b : Nat → Var → Expr Loc, ∀ m (X : Fin m → Collect Loc) Y,
      (∀ j, ∃ r, Sees (X j) r) →
      ((∀ i Q, (∀ j, Sat (observe (extend (fromInput (b i)) (X j))) Q) →
        Sat (observe (extend (fromInput (b i)) Y)) Q) ↔
       ∀ (k : Var → Expr Loc) Q, (∀ j, Sat (observe (extend (fromInput k) (X j))) Q) →
        Sat (observe (extend (fromInput k) Y)) Q) := by
  classical
  obtain ⟨u,basis⟩ := unary_basis Loc
  obtain ⟨pack,joint⟩ := joint_observations u
  obtain ⟨l,onto⟩ := lists
  let b := fun i => pack (fun n => n ∈ l i)
  refine ⟨b,?_⟩
  intro m X Y ok
  refine ⟨?_,fun all i => all (b i)⟩
  intro tests k Q h
  let S := fun Z => ∃ j, Z = X j
  have legal : ∀ Z, S Z → ∃ r, Sees Z r := by rintro _ ⟨j,rfl⟩; exact ok j
  have covered : saturate (fun c => ∃ e : Var → Expr Loc, c = fromInput e) S Y := by
    apply (basis_replay_iff basis legal).mpr
    apply Classical.byContradiction; intro no
    let D := fun i => ∀ Z, S Z → ¬ observe (extend (fromInput (u i)) Z) none
    let E := fun j i => observe (extend (fromInput (u i)) (X j)) =
      observe (extend (fromInput (u i)) Y)
    have bad (j) : ∃ t : Option Nat, (∀ i, t = some i → D i) ∧
        (observe (X j) = observe Y → ∃ i, t = some i ∧ ¬ E j i) := by
      by_cases d : observe (X j) = observe Y
      · have fail : ∃ i, D i ∧ ¬ E j i := by
          apply Classical.byContradiction; intro a
          exact no ⟨_,⟨j,rfl⟩,d,fun i z => Classical.byContradiction fun ne => a ⟨i,z,ne⟩⟩
        obtain ⟨i,p,n⟩ := fail
        exact ⟨some i,fun _ e => Option.some.inj e ▸ p,fun _ => ⟨_,rfl,n⟩⟩
      · exact ⟨none,by simp,fun e => (d e).elim⟩
    obtain ⟨pick,p⟩ := Classical.axiomOfChoice bad
    let xs := (List.finRange m).filterMap pick
    obtain ⟨n,t⟩ := onto xs
    have full : ∀ R, (∀ Z, S Z → Sat (observe (extend (fromInput (pack (· ∈ xs))) Z)) R) →
        Sat (observe (extend (fromInput (pack (· ∈ xs))) Y)) R := by
      rw [← t]
      exact fun R a => tests n R (fun j => a _ ⟨j,rfl⟩)
    have safe (i) (e : i ∈ xs) : D i := by
      obtain ⟨j,_,g⟩ := List.mem_filterMap.mp e
      exact (p j).1 i g
    obtain ⟨_,⟨j,rfl⟩,d,eq⟩ := (joint _ S Y legal).mp full safe
    obtain ⟨i,g,ne⟩ := (p j).2 d
    exact ne (eq i (List.mem_filterMap.mpr ⟨j,List.mem_finRange _,g⟩))
  apply covered _ ⟨k,rfl⟩
  rintro _ ⟨j,rfl⟩
  exact h j

end
end CSL.HeapLang
