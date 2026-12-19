import CSL.CommandReviewName

/-! Two reviewers use a named scratch-address comparison for different
reasons. Both keep the same ordinary three-state audit contract. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {v : Bool} {h : Heap Loc} {c : Cmd Loc}

/-- Matching the declared name bypasses the optional veto. -/
def bypass (x y p : Value Loc) : Cmd Loc := onMatch x p Cmd.skip (veto x y)

/-- A positive result always supports a veto. A negative result is
forwarded only on a match. Otherwise the request stays pending. -/
def delay (x y p : Value Loc) : Cmd Loc :=
  [cmd| if: *x then {veto x y} else {onMatch x p Cmd.skip diverge}]

theorem bypass_source :
    Source (fun ι : Fin 3 → Loc =>
      review (.loc (ι 0)) ;; bypass (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2))) :=
  .seq (review_source.reindex (fun _ => 0))
    (onMatch_source 0 2 .skip (veto_source.reindex Fin.castSucc))

theorem delay_source :
    Source (fun ι : Fin 3 → Loc =>
      review (.loc (ι 0)) ;; delay (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2))) :=
  .seq (review_source.reindex (fun _ => 0))
    (.branch (.load (.port 0)) (veto_source.reindex Fin.castSucc) (onMatch_source 0 2 .skip .diverge))

theorem veto_answer (m : decision (.loc q) (.loc r) k true h) (a : Allocator Loc) (z) :
    veto (.loc q) (.loc r) h a z ↔
      ∃ g v, decision (.loc q) (.loc r) k v g ∧ z = some g := by
  have one : Atom (decision (.loc q) (.loc r) k true) (Group.one h) :=
    upper_unique (fun _ _ i j => decision_one i j) (upper_atom.mpr (by rintro _ rfl; exact m))
  obtain ⟨s,o,d⟩ := (veto_yes _ _ _).test a h one
  cases z with
  | none =>
    exact ⟨fun e => (o.safe e).elim,by rintro ⟨_,_,_,bad⟩; contradiction⟩
  | some g =>
    rw [o.mem,decision_cases d]
    exact ⟨fun ⟨v,i⟩ => ⟨g,v,i,rfl⟩,by rintro ⟨_,v,i,e⟩; cases Option.some.inj e; exact ⟨v,i⟩⟩

/-- Each possible input decision can contribute a subset, including
the empty set. Each required output has one guaranteed source. -/
private theorem audit
    (bound : ∀ h v, decision (.loc q) (.loc r) k v h → ∀ a z, c h a z →
      ∃ g w, decision (.loc q) (.loc r) k w g ∧ z = some g)
    (cover : ∀ w, ∃ v, ∀ h, decision (.loc q) (.loc r) k v h → ∀ a g,
      decision (.loc q) (.loc r) k w g → c h a (some g)) :
    Triple (reviews (.loc q) (.loc r) k) (review (.loc q) ;; c)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))) := by
  apply (review_spec _ _ _).bind
  rintro X ⟨s,obs,m⟩
  refine ⟨s,sees_extend obs ?_ ?_,m⟩
  · intro a h i bad
    obtain ⟨v,d⟩ := (decision_cases m _).mp (seen obs i)
    obtain ⟨_,_,_,eq⟩ := bound h v d a _ bad
    contradiction
  intro g
  rw [decision_cases m]
  constructor
  · rintro ⟨w,d⟩
    obtain ⟨v,take⟩ := cover w
    obtain ⟨h,i,j⟩ := decision_present m v
    obtain ⟨a,x⟩ := origin obs i
    exact ⟨a,h,x,take h j a g d⟩
  · rintro ⟨a,h,i,run⟩
    obtain ⟨v,d⟩ := (decision_cases m _).mp (seen obs i)
    obtain ⟨_,w,t,eq⟩ := bound h v d a _ run
    cases Option.some.inj eq
    exact ⟨w,t⟩

theorem bypass_spec (q r t : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (reviews x y k) (review x ;; bypass x y (.loc t))
      (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) := by
  intro x y
  apply audit
  · intro h v d a z run
    have bit : h.get q = some (.bool v) := load_cell d
    obtain ⟨b,_,e⟩ := (onMatch_eval bit _ _ t a z).mp run
    split at e
    · exact ⟨h,v,d,e⟩
    cases v
    · have f : load (val x) h = some (.bool false) := bit
      rw [veto,branch,f] at e
      exact ⟨h,false,d,e⟩
    exact (veto_answer d a z).mp e
  intro v
  refine ⟨v,?_⟩
  intro h d a g j
  have bit : h.get q = some (.bool v) := load_cell d
  obtain ⟨b,o⟩ := a.ready h
  rw [← decision_one d j]
  apply (onMatch_eval bit _ _ t a _).mpr
  refine ⟨b,o,?_⟩
  split
  · rfl
  rw [veto,branch,show load (val x) h = some (.bool v) from bit]
  cases v
  · rfl
  exact (either_eval ..).mpr (.inl rfl)

theorem delay_spec (q r t : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (reviews x y k) (review x ;; delay x y (.loc t))
      (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) := by
  intro x y
  apply audit
  · intro h v d a z run
    have bit : h.get q = some (.bool v) := load_cell d
    rw [delay,branch,show load (val x) h = some (.bool v) from bit] at run
    cases v
    · obtain ⟨_,_,e⟩ := (onMatch_eval bit Cmd.skip diverge t a z).mp run
      split at e
      · exact ⟨h,false,d,e⟩
      contradiction
    exact (veto_answer d a z).mp run
  intro v
  refine ⟨true,?_⟩
  intro h d a g j
  rw [delay,branch,show load (val x) h = some (.bool true) from load_cell d]
  exact (veto_answer d a _).mpr ⟨g,v,j,rfl⟩

end
end CSL.Cmd.Settlement
