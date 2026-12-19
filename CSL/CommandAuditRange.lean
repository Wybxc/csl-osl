import CSL.CommandMarkedExit

/-! The direct score test gets the two decisions from distinct
requests. The two groups of logs can therefore be set independently,
even after the customer has opened and closed its workspace. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d t : Loc} {k : Int}
  {h : Heap Loc} {s : Group (Heap Loc)}

/-- No progress is assumed of a pending input. -/
private theorem pending_silent {F : HProp Loc} (p : hsep (pt (.loc q) .unit) F h)
    (a : Allocator Loc) (tail : Cmd Loc) (g) :
    ¬ (review (.loc q) ;; tail) h a (some g) := by
  obtain ⟨u,f,cut,rfl,w,_⟩ := p
  rw [pt_loc] at w
  subst u
  have sim := ((review_source.program (fun _ => q)).simulates a _ f cut
    (review_pending q _ _)).2
  rw [seq,extend_apply,Outcome.normal]
  rintro ⟨x,i,_⟩
  obtain ⟨_,m,_⟩ := (sim _).mp i
  exact review_pending q _ _ m

/-- Assemble actual policy-input incidences for two requested
columns, sharing the same fixed workspace in every occurrence. -/
private theorem supply_columns (qr : q ≠ r) (qt : q ≠ t) (qd : q ≠ d)
    (rt : r ≠ t) (rd : r ≠ d) (dt : d ≠ t) (k : Int)
    {u f : Group (Heap Loc)}
    (yes : Resource (pt (.loc d) (.bool true)) (retryOutcomes (.loc q)) u)
    (no : Resource (pt (.loc d) (.bool false)) (retryOutcomes (.loc q)) f) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let code := review x ;; keepDecision x y z
    let W := fun g => ∃ t, hsep (pt z (.loc t)) (pt (.loc t) .unit) g
    ∃ X s, Sees X s ∧ Resource W (reviews x y k) s ∧
      ∀ g, (u.union f).has g ↔ ∃ a h, X a (some h) ∧ code h a (some g) := by
  intro x y z code W
  let T := hsep (pt (.loc t) .unit) (pt z (.loc t))
  let w := (Heap.cell d (.loc t)).put t (some .unit)
  have good : T w := cell_intro (Heap.get_other _ _ dt.symm) (by simp [z])
  have freeQ : w.get q = none := by simp [w,Heap.cell,Heap.get_other _ _ qt,Heap.get_other _ _ qd]
  have freeR : w.get r = none := by simp [w,Heap.cell,Heap.get_other _ _ rt,Heap.get_other _ _ rd]
  let p := w.put q (some .unit)
  let l := (w.put r (some (.int k))).put q (some (.int 1))
  let j := w.put q (some (.int 0))
  have idle : hsep (pt x .unit) T p := cell_intro freeQ good
  have pos : hsep (hsep (pt x (.int 1)) (pt y (.int k))) T l := by
    rw [hsep_assoc]
    exact cell_intro (by rwa [Heap.get_other _ _ qr]) (cell_intro freeR good)
  have neg : hsep (pt x (.int 0)) T j := cell_intro freeQ good
  have made := review_source.program (fun _ => q)
  obtain ⟨A,⟨a,i⟩,left⟩ := realize_column qr qt qd rt rd dt made
    (cell_unique _ _ (pt_unique _ _)) (review_positive x y k) pos yes
  have decline : Triple (Atom (pt x (.int 0))) (review x) (Atom (decision x y k false)) := by
    simpa only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp] using review_decline x
  obtain ⟨B,⟨b,m⟩,right⟩ := realize_column qr qt qd rt rd dt made
    (pt_unique _ _) decline neg no
  let s := (Group.one p).union ((Group.one l).union (Group.one j))
  let X : Collect Loc (Heap Loc) := fun a o =>
    o = some p ∨ (A a ∧ o = some l) ∨ (B a ∧ o = some j)
  have seen : Sees X s := by
    constructor
    · rintro ⟨_,e|⟨_,e⟩|⟨_,e⟩⟩ <;> cases e
    intro h
    constructor
    · rintro ⟨_,e|⟨_,e⟩|⟨_,e⟩⟩
      · exact .inl (Option.some.inj e)
      · exact .inr (.inl (Option.some.inj e))
      · exact .inr (.inr (Option.some.inj e))
    · rintro (rfl|rfl|rfl)
      · exact ⟨a,.inl rfl⟩
      · exact ⟨a,.inr (.inl ⟨i,rfl⟩)⟩
      · exact ⟨b,.inr (.inr ⟨m,rfl⟩)⟩
  have part {F : HProp Loc} {h : Heap Loc} (one : ∀ ⦃i j⦄, F i → F j → i = j)
      (entry : hsep F T h) : Resource W (Atom F) (Group.one h) := by
    apply resource_mono (upper_unique one)
    rw [resource_upper_atom]
    apply upper_atom.mpr
    rintro _ rfl
    obtain ⟨g,f,cut,e,j,u⟩ := entry
    exact ⟨g,f,cut,e,j,t,by rw [hsep_comm]; exact u⟩
  refine ⟨X,s,seen,?_,?_⟩
  · unfold reviews
    rw [resource_plus,resource_plus]
    exact plus_iff.mpr ⟨_,_,rfl,part (pt_unique ..) idle,plus_iff.mpr ⟨_,_,rfl,
      part (cell_unique _ _ (pt_unique _ _)) pos,part (pt_unique ..) neg⟩⟩
  intro g
  constructor
  · rintro (v|v)
    · obtain ⟨a,i,m⟩ := (left g).mp v
      exact ⟨a,l,.inr (.inl ⟨i,rfl⟩),m⟩
    · obtain ⟨a,i,m⟩ := (right g).mp v
      exact ⟨a,j,.inr (.inr ⟨i,rfl⟩),m⟩
  · rintro ⟨a,h,e|⟨i,e⟩|⟨i,e⟩,m⟩ <;> cases Option.some.inj e
    · exact (pending_silent idle a _ g m).elim
    · exact .inl ((left g).mpr ⟨a,i,m⟩)
    · exact .inr ((right g).mpr ⟨a,i,m⟩)

theorem direct_public_iff (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (k : Int) (old : Value Loc) (R : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let B := fun b => Resource (pt z (.bool b)) (retryOutcomes x)
    Triple (Resource (pt z old) (reviews x y k)) (auditedLog x y z (review x)) R ↔
      (Plus (B true) (B false) ⊢ᶜ R) := by
  intro x y z B
  refine ⟨?_,(direct_columns q r d k old).weaken⟩
  intro test s input
  obtain ⟨u,f,rfl,yes,no⟩ := plus_iff.mp input
  obtain ⟨t,away⟩ := InfiniteLoc.fresh [q,r,d]
  have dist : t ≠ q ∧ t ≠ r ∧ t ≠ d := by simpa using away
  obtain ⟨X,w,obs,first,whole⟩ := supply_columns qr dist.1.symm qd dist.2.1.symm rd dist.2.2.symm
    k yes no
  have supplied := (audit_open_iff d old (review_source.program (fun _ => q))
    (review_layout q r k)).mp test
  obtain ⟨g,out,ok⟩ := supplied.run obs first
  have same : u.union f = g := Group.ext fun h => (whole h).trans (exit_iff out h).symm
  rwa [same]

end
end CSL.Cmd.Settlement
