import CSL.CommandLogAlternatives

/-! Sharpness of the public log contract for one fixed, initialized
workspace. The alternatives range over actual execution families,
including families with several policies for a single input. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {h : Heap Loc}

/-- Use the same realizations both with a supplied cell and with a
rooted workspace. Only the availability of the old ledger matters. -/
theorem retry_offers {base : Heap Loc} (yes : base.get r = none)
    {s : Group (Heap Loc)} (bound : retryOutcomes (.loc q) s) :
    let state := fun (b j : Loc) =>
      Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)
    ∃ A : Allocator Loc → Prop, ∀ g, s.has g ↔ ∃ a, A a ∧ ∃ b, a.offers base b ∧
      ∃ j, a.offers base j ∧ g = state b j := by
  intro state
  obtain ⟨p,away⟩ := (base.put r (some .unit)).fresh
  have dist : p ≠ r := by rintro rfl; simp at away
  have no : base.get p = none := by rwa [Heap.get_other _ _ dist] at away
  rcases bound with safe|all
  · refine ⟨(fun a => ∃ b, base.get b = none ∧
      s.has (state b b) ∧ a = prefer (fun _ => b)),?_⟩
    intro g
    constructor
    · intro i
      have single : ∃ b, base.get b = none ∧ g = state b b := by
        rcases upper_atom.mp safe i with m|m
        · exact ⟨p,no,by simpa [state,dist] using m⟩
        · exact ⟨r,yes,by simpa [state] using m⟩
      obtain ⟨b,unused,rfl⟩ := single
      have offer : (prefer (fun _ => b)).offers base b := (prefer_free unused _).mpr rfl
      exact ⟨_,⟨b,unused,i,rfl⟩,b,offer,b,offer,rfl⟩
    · rintro ⟨_,⟨a,spare,m,rfl⟩,b,w,j,l,rfl⟩
      have e : b = a := (prefer_free spare _).mp w
      have f : j = a := (prefer_free spare _).mp l
      rwa [e,f]
  · refine ⟨(· = Allocator.allFree),?_⟩
    intro g
    rw [all]
    constructor
    · rintro ((m|m)|m)
      · exact ⟨_,rfl,p,no,p,no,by simpa [state,dist] using m⟩
      · exact ⟨_,rfl,r,yes,r,yes,by simpa [state] using m⟩
      · exact ⟨_,rfl,r,yes,p,no,by simpa [state,dist] using m⟩
    · rintro ⟨_,_,b,_,j,_,rfl⟩
      by_cases e : b = r
      · by_cases f : j = r <;> simp [state,e,f]
      · simp [state,e]

/-- Fix even the exact initial decision. Every group allowed by the
contract can be produced. In particular the two good states together
can be obtained with two policies, without a failure. -/
theorem log_attains (qr : q ≠ r) (rt : r ≠ t)
    (first : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h)
    {u : Group (Heap Loc)}
    (post : Resource (pt (.loc t) .unit) (retryOutcomes (.loc q)) u) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let code := (stamp x y ;; publish x z) ;; logRetry x y z
    ∃ X, Sees X (Group.one h) ∧ Sees (extend code X) u := by
  intro x y z code
  let T := Heap.cell t (.unit : Value Loc)
  let base := (Heap.cell q .unit).join T
  let state := fun (b j : Loc) =>
    Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)
  obtain ⟨s,bound,cover,give⟩ := post
  have build (A : Allocator Loc → Prop)
      (eq : ∀ g, s.has g ↔ ∃ a, A a ∧ ∃ b, a.offers base b ∧
        ∃ j, a.offers base j ∧ g = state b j) :
      ∃ X, Sees X (Group.one h) ∧ Sees (extend code X) u := by
    let X : Collect Loc (Heap Loc) := fun a o => A a ∧ o = some h
    obtain ⟨g,i⟩ := s.live
    obtain ⟨a,v,_⟩ := (eq g).mp i
    have obs : Sees X (Group.one h) := by
      constructor
      · rintro ⟨_,_,bad⟩; cases bad
      intro k
      exact ⟨by rintro ⟨_,_,e⟩; exact Option.some.inj e,by rintro rfl; exact ⟨a,v,rfl⟩⟩
    refine ⟨X,obs,sees_extend obs ?_ ?_⟩
    · rintro a k ⟨_,e⟩ bad
      cases Option.some.inj e
      obtain ⟨_,_,_,_,impossible⟩ := (log_decision_eval first a _).mp bad
      cases impossible
    intro w
    constructor
    · intro k
      obtain ⟨g,f,_,rfl,m,v⟩ := cover w k
      rw [pt_loc] at v
      subst f
      obtain ⟨a,j,b,offer,l,other,rfl⟩ := (eq g).mp m
      exact ⟨a,h,⟨j,rfl⟩,(log_decision_eval first a _).mpr ⟨b,offer,l,other,rfl⟩⟩
    · rintro ⟨a,k,⟨j,e⟩,run⟩
      cases Option.some.inj e
      obtain ⟨b,offer,l,other,v⟩ := (log_decision_eval first a _).mp run
      obtain ⟨f,_,p,i⟩ := give _ ((eq _).mpr ⟨a,j,b,offer,l,other,rfl⟩)
      rw [pt_loc] at p
      subst f
      exact (Option.some.inj v).symm ▸ i
  have yes : base.get r = none := by simp [base,T,Heap.cell,Heap.get_other _ _ qr.symm,
    Heap.get_other _ _ rt]
  obtain ⟨A,eq⟩ := retry_offers yes bound
  exact build A eq

/-- With one fixed allocator and one installed cell the two good
states together force failure. After observing a union of policies
this implication is invalid. -/
theorem retry_mix (first : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h)
    (a : Allocator Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let code := (stamp x y ;; publish x z) ;; logRetry x y z
    let occurs := fun w => code h a (some ((Heap.cell q w).join (Heap.cell t .unit)))
    occurs (.bool false) ↔ occurs (.bool true) ∧ occurs .unit := by
  intro x y z code occurs
  refine ⟨retry_siblings first a (Heap.join_owned (Heap.get_cell ..)),?_⟩
  rintro ⟨success,skipRetry⟩
  obtain ⟨b,l,j,_,eq⟩ := (log_decision_eval first a _).mp success
  obtain ⟨p,k,u,_,other⟩ := (log_decision_eval first a _).mp skipRetry
  have pos := congrArg (fun g => Heap.get g q) (Option.some.inj eq)
  have neg := congrArg (fun g => Heap.get g q) (Option.some.inj other)
  have br : b = r := by
    by_cases e : b = r
    · exact e
    simp [e,Heap.join] at pos
  subst b
  have different : p ≠ r := by
    rintro rfl
    simp [Heap.join] at neg
  exact (log_decision_eval first a _).mpr ⟨r,l,p,k,by simp [different]⟩

/-- For any one well-formed decision the contract is the strongest
public postcondition. It already accounts for all ways of grouping
the allocator-indexed executions of that very same heap. -/
theorem log_public_iff (qr : q ≠ r) (rt : r ≠ t)
    (first : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h) (Q : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let code := (stamp x y ;; publish x z) ;; logRetry x y z
    Triple (Atom (fun g => g = h)) code Q ↔
      (Resource (pt z .unit) (retryOutcomes x) ⊢ᶜ Q) := by
  intro x y z code
  constructor
  · intro test u p
    obtain ⟨_,obs,out⟩ := log_attains qr rt first p
    exact (sat_iff out Q).mp (test _ ⟨_,obs,fun _ => Iff.rfl⟩)
  · intro bound
    apply (log_outcomes q r t).consequence _ bound
    rw [resource_upper_atom]
    exact fun _ p => upper_atom.mpr (fun _ i => ((p _).mp i).symm ▸ first)

/-- Union of two executions of one decision can have both good
states and no failure. Such a group cannot come from one policy. -/
theorem two_good_states (qr : q ≠ r) (rt : r ≠ t) (qt : q ≠ t)
    (first : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let code := (stamp x y ;; publish x z) ;; logRetry x y z
    let good := fun w => (Heap.cell q w).join (Heap.cell t .unit)
    let u := (Group.one (good .unit)).union (Group.one (good (.bool true)))
    (∃ X, Sees X (Group.one h) ∧ Sees (extend code X) u) ∧
      (∀ a, ¬ Represents (code h a) u) := by
  intro x y z code good u
  constructor
  · apply log_attains qr rt first
    let s := (Group.one (Heap.cell q .unit)).union (Group.one (Heap.cell q (.bool true)))
    have ok : retryOutcomes x s := by
      left
      apply upper_atom.mpr
      rintro _ (rfl|rfl) <;> simp [x]
    refine ⟨s,ok,?_,?_⟩
    · rintro _ (rfl|rfl)
      · exact ⟨_,_,cell_disjoint qt .unit .unit,rfl,.inl rfl,by simp⟩
      · exact ⟨_,_,cell_disjoint qt (.bool true) .unit,rfl,.inr rfl,by simp⟩
    · rintro _ (rfl|rfl)
      · exact ⟨_,cell_disjoint qt .unit .unit,by simp,.inl rfl⟩
      · exact ⟨_,cell_disjoint qt (.bool true) .unit,by simp,.inr rfl⟩
  · intro a obs
    have bad := (retry_mix first a).mpr ⟨(obs.mem _).mpr (.inr rfl),(obs.mem _).mpr (.inl rfl)⟩
    rcases (obs.mem _).mp bad with e|e <;>
      have eq := congrArg (fun g => Heap.get g q) e <;> simp [good,Heap.join] at eq

end
end CSL.Cmd.Settlement
