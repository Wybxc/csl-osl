import CSL.Saturation
import CSL.Scope

/-! Many safe tests can be matched by the same original execution.
The test number is ordinary integer data in the result of an experiment.
There is no change to the allocation interface or the state. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {X Y : Collect Loc}

/-- The unit branch ensures collective progress. Every other branch
identifies its own contributions without changing their final heaps. -/
def survey (number : I → Nat) (tests : I → Var → Expr Loc) (x : Var) : Expr Loc :=
  choices fun i : Option I => match i with
    | none => unit
    | some j => pair (int (number j)) (tests j x)

private theorem mark (n : Nat) (k : Var → Expr Loc) :
    fromInput (fun x => pair (int n) (k x)) =
      fromInput k ;; CSL.ret (Value.pair (.int n)) := by
  funext x
  unfold fromInput pair int input
  dsimp only
  simp only [Raw.binary,Raw.let_val,Raw.let_run]
  rfl

private theorem survey_code (number : I → Nat) (tests : I → Var → Expr Loc) :
    fromInput (survey number tests) = choice (fun i : Option I => match i with
    | none => constVal .unit
    | some j => fromInput (tests j) ;; CSL.ret (.pair (.int (number j)))) := by
  unfold survey; rw [fromInput_choices]
  apply congrArg choice
  funext i; cases i with
  | none => rfl
  | some j => exact mark _ _

theorem survey_fault (number : I → Nat) (tests : I → Var → Expr Loc) (X : Collect Loc) :
    observe (extend (fromInput (survey number tests)) X) none ↔
      observe X none ∨ ∃ i, observe (extend (fromInput (tests i)) X) none := by
  rw [survey_code]
  simp only [observe,extend_apply,Outcome.fault,choice]
  constructor
  · rintro ⟨a,m|⟨x,h,i,f⟩⟩
    · exact .inl ⟨a,m⟩
    · cases i with
      | none => cases f
      | some i =>
        rcases seq_fault.mp f with u|⟨_,_,u⟩
        · exact .inr ⟨i,a,.inr ⟨x,h,u⟩⟩
        · cases u
  · rintro (⟨a,m⟩|⟨i,a,m|⟨x,h,u⟩⟩)
    · exact ⟨a,.inl m⟩
    · exact ⟨a,.inl m⟩
    · exact ⟨a,.inr ⟨x,h,some i,seq_fault.mpr (.inl u)⟩⟩

theorem survey_row {number : I → Nat} (inj : ∀ i j, number i = number j → i = j)
    (tests : I → Var → Expr Loc) (X : Collect Loc) (i : I) (y : Row Loc) :
    observe (extend (fromInput (survey number tests)) X)
      (some (.pair (.int (number i)) y.1,y.2)) ↔
    observe (extend (fromInput (tests i)) X) (some y) := by
  rw [survey_code]
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨x,h,j,e⟩ := step.mp m
    cases j with
    | none => cases e
    | some j =>
      obtain ⟨⟨v,g⟩,w,d⟩ := seq_normal.mp e
      change some (Value.pair (.int (number i)) y.1,y.2) =
        some (Value.pair (.int (number j)) v,g) at d
      obtain ⟨⟨eq,rfl⟩,rfl⟩ := Prod.mk.inj (Option.some.inj d) |>.imp_left Value.pair.inj
      have same : i = j := inj _ _ (Int.ofNat.inj (Value.int.inj eq))
      subst j
      exact ⟨a,step.mpr ⟨x,h,w⟩⟩
  · rintro ⟨a,m⟩
    obtain ⟨x,h,u⟩ := step.mp m
    refine ⟨a,step.mpr ⟨x,h,some i,?_⟩⟩
    exact seq_normal.mpr ⟨y,u,rfl⟩

theorem survey_valid {S : Collect Loc → Prop} (legal : ∀ X, S X → ∃ r, Sees X r)
    (number : I → Nat) (tests : I → Var → Expr Loc)
    (safe : ∀ i X, S X → ¬ observe (extend (fromInput (tests i)) X) none)
    (X : Collect Loc) (p : S X) :
    Sat (observe (extend (fromInput (survey number tests)) X)) (fun _ => True) := by
  obtain ⟨r,h⟩ := legal X p
  obtain ⟨x,m⟩ := r.live
  obtain ⟨a,g⟩ := origin h m
  have u : observe (extend (fromInput (survey number tests)) X) (some (.unit,x.2)) := by
    rw [survey_code]; exact ⟨a,step.mpr ⟨x,g,none,rfl⟩⟩
  refine ⟨⟨_,_,u⟩,⟨?_,fun _ => Iff.rfl⟩,trivial⟩
  rw [survey_fault]
  exact fun e => e.elim h.safe (by rintro ⟨i,t⟩; exact safe i X p t)

/-- Successful equality of the packed results implies equality for all
branches. They need not all have made progress. -/
theorem survey_decode {number : I → Nat} (inj : ∀ i j, number i = number j → i = j)
    (tests : I → Var → Expr Loc)
    (ok : ¬ observe (extend (fromInput (survey number tests)) X) none)
    (e : observe (extend (fromInput (survey number tests)) X) =
      observe (extend (fromInput (survey number tests)) Y)) (i : I) :
    observe (extend (fromInput (tests i)) X) =
      observe (extend (fromInput (tests i)) Y) := by
  funext z; apply propext
  cases z with
  | none =>
    apply iff_of_false
    · intro bad
      exact ok ((survey_fault ..).mpr (.inr ⟨i,bad⟩))
    · intro bad
      apply ok
      rw [e]
      exact (survey_fault ..).mpr (.inr ⟨i,bad⟩)
  | some y =>
    rw [← survey_row inj tests X,← survey_row inj tests Y,e]

/-- One witness suffices simultaneously for any numbered family
of safe tests, even those that return no normal result. -/
theorem survey_replay {S : Collect Loc → Prop} (legal : ∀ X, S X → ∃ r, Sees X r)
    {number : I → Nat} (inj : ∀ i j, number i = number j → i = j)
    (tests : I → Var → Expr Loc)
    (safe : ∀ i X, S X → ¬ observe (extend (fromInput (tests i)) X) none)
    (m : saturate (fun c => ∃ k, c = fromInput k) S Y) :
    ∃ X, S X ∧ ∀ i, observe (extend (fromInput (tests i)) X) =
      observe (extend (fromInput (tests i)) Y) := by
  let b := survey number tests
  obtain ⟨X,p,e⟩ := saturate_iff.mp m (fromInput b) ⟨_,rfl⟩
    (survey_valid legal number tests safe)
  obtain ⟨_,g,_⟩ := survey_valid legal number tests safe X p
  exact ⟨X,p,survey_decode inj tests g.safe e⟩


/-- Equality in every selected coordinate, and on the input for the
progress branch, suffices even if some branches fault or are silent. -/
theorem survey_congr (number : I → Nat) (tests : I → Var → Expr Loc)
    (base : observe X = observe Y)
    (same : ∀ i, observe (extend (fromInput (tests i)) X) =
      observe (extend (fromInput (tests i)) Y)) :
    observe (extend (fromInput (survey number tests)) X) =
      observe (extend (fromInput (survey number tests)) Y) := by
  have dist (fs : Option I → Comp Loc) (M : Collect Loc) (z) :
      observe (extend (choice fs) M) z ↔ ∃ i, observe (extend (fs i) M) z := by
    simp only [observe,extend_apply,Outcome.bind_mem,choice]
    constructor
    · rintro ⟨a,b|⟨x,h,i,m⟩⟩
      · exact ⟨none,a,.inl b⟩
      · exact ⟨i,a,.inr ⟨x,h,m⟩⟩
    · rintro ⟨i,a,b|⟨x,h,m⟩⟩
      · exact ⟨a,.inl b⟩
      · exact ⟨a,.inr ⟨x,h,i,m⟩⟩
  have direct (e : Value Loc → Value Loc) {M N : Collect Loc} (h : observe M = observe N) :
      observe (extend (CSL.ret e) M) = observe (extend (CSL.ret e) N) := by
    have t : Blind (CSL.ret e) := fun _ _ _ => rfl
    rw [t.observe_bind,t.observe_bind,h]
  rw [survey_code]; funext z; apply propext
  rw [dist,dist]
  apply exists_congr
  intro i
  cases i with
  | none => exact Iff.of_eq (congrFun (direct (fun _ => .unit) base) z)
  | some i =>
    simp only [extend_seq,direct _ (same i)]

end
end CSL.HeapLang
