import CSL.FactorTests
import CSL.BatchCases

/-! Two distinct boundaries of the representation result. The original
suffix can require information that an alternative factorization avoids.
An interpretation on separated modes can depend on a joint hit. -/
namespace CSL
noncomputable section
open HeapLang Requery Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- A legal pointer experiment. At every policy both input flags are
available, so testing pointer reuse against the chosen flag gives both
answers again. No public cut works for that test. Identity gives exactly
the same composite and has a public cut. -/
theorem same_composite_different_cut :
    let f := fromInput (Loc := Loc) Counter.coin
    let Q := Lower (AtRow (flagRow true))
    (f ;; compareAgain) = (f ;; CSL.ret id) ∧ HasCut (UnitAtom emp) f (CSL.ret id) Q ∧
      ¬ HasCut (UnitAtom emp) f compareAgain Q := by
  intro f Q
  have right : (f ;; CSL.ret id) = f := by
    funext x; change (f x >>= pure) = f x; rw [bind_pure]
  have eq : (f ;; compareAgain) = f := by
    funext x a z; apply propext
    rw [show f = fromInput Counter.coin from rfl,Counter.coin_eval]
    constructor
    · intro m
      rcases (Outcome.bind_mem ..).mp m with ⟨_,b⟩|⟨y,u,t⟩
      · rcases (Counter.coin_eval ..).mp b with e|e <;> cases e
      obtain ⟨v,_,e⟩ := (compare_eval ..).mp t
      have h : y.2 = x.2 := by
        rcases (Counter.coin_eval ..).mp u with j|j <;> cases Option.some.inj j <;> rfl
      rw [e,h]
      cases decide (Value.bool v = y.1) <;> simp
    · have hit (b : Bool) : (f ;; compareAgain) x a (some (.bool b,x.2)) := by
        obtain ⟨v,h⟩ := reuse_live a x.2
        let i := if b then v else !v
        have o : f x a (some (.bool i,x.2)) := (Counter.coin_eval ..).mpr (by cases i <;> simp)
        refine seq_normal.mpr ⟨_,o,(compare_eval ..).mpr ⟨v,h,?_⟩⟩
        change some (Value.bool (Loc := Loc) b,x.2) =
          some (Value.bool (decide (Value.bool (Loc := Loc) v = .bool i)),x.2)
        cases b <;> cases v <;> simp [i]
      rintro (rfl|rfl)
      · exact hit true
      · exact hit false
  have h := choice_no_cut (Loc := Loc)
  have t : Triple (UnitAtom emp) f Q := eq ▸ h.2.1
  refine ⟨eq.trans right.symm,?_,h.2.2⟩
  exact ⟨Q,t,Triple.identity Q⟩

namespace HeapLang

/-- A request for both flags is encoded by unit. An individual request
just returns the argument. The second client additionally returns
the original request, leaving individual replies unchanged. -/
def dispatch (x : Var) : Expr Loc := [heap| if: x = #() then {Counter.coin x} else x]

private theorem dispatch_eval (v : Value Loc) (a : Allocator Loc) (z) :
    fromInput dispatch (v,.emp) a z ↔
      if v = .unit then ∃ b, z = some (flagRow b) else z = some (v,.emp) := by
  change (Raw.ifThenElse (Raw.equal (Raw.val v) (Raw.val .unit))
    ((choose (bool true) (bool false)).eval 1 (fun _ => v))
    (Raw.val v)).run (v,.emp) a z ↔ _
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  by_cases e : v = .unit
  · simp only [e,decide_true,ite_true]
    constructor
    · rintro ⟨i,m⟩; cases i
      · exact ⟨false,m⟩
      · exact ⟨true,m⟩
    · rintro ⟨b,rfl⟩; exact ⟨b,by cases b <;> rfl⟩
  · simp only [e,decide_false,Bool.false_eq_true,ite_false]
    rfl

private theorem dispatch_at {X : Collect Loc} {v : Value Loc}
    (h : Sees X (Group.one (v,.emp))) (z) :
    observe (extend (fromInput dispatch) X) z ↔
      if v = .unit then ∃ b, z = some (flagRow b) else z = some (v,.emp) := by
  constructor
  · rintro ⟨a,m⟩
    rcases (Outcome.bind_mem ..).mp m with ⟨_,k⟩|⟨w,l,g⟩
    · exact (h.safe ⟨a,k⟩).elim
    have eq : w = (v,.emp) := seen h l
    subst w
    exact (dispatch_eval ..).mp g
  · intro m
    obtain ⟨a,k⟩ := origin h (x := (v,.emp)) rfl
    exact ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨_,k,(dispatch_eval ..).mpr m⟩)⟩

private theorem dispatchExtra_eval (v : Value Loc) (a : Allocator Loc) (z) :
    fromInput (fun x => choose (dispatch x) (var x)) (v,.emp) a z ↔
      fromInput dispatch (v,.emp) a z ∨ z = some (v,.emp) := by
  constructor
  · rintro ⟨b,m⟩; cases b
    · exact .inr m
    · exact .inl m
  · rintro (m|m)
    · exact ⟨true,m⟩
    · exact ⟨false,m⟩

/-- A monotone group interpretation on every separate mode.
The extra reply is determined by a conjunction of two hits. -/
theorem dispatch_extra {X : Collect Loc} {v : Value Loc}
    (h : Sees X (Group.one (v,.emp))) (z) :
    let f := fromInput (Loc := Loc) dispatch
    let c := fromInput (Loc := Loc) (fun x => choose (dispatch x) (var x))
    observe (extend c X) z ↔ observe (extend f X) z ∨
      (z = some (.unit,.emp) ∧ ∀ b, observe (extend f X) (some (flagRow b))) := by
  intro f c
  have eq : observe (extend c X) z ↔ observe (extend f X) z ∨ z = some (v,.emp) := by
    constructor
    · rintro ⟨a,m⟩
      rcases (Outcome.bind_mem ..).mp m with ⟨_,k⟩|⟨w,l,g⟩
      · exact (h.safe ⟨a,k⟩).elim
      have e : w = (v,.emp) := seen h l
      subst w
      exact (dispatchExtra_eval ..).mp g |>.imp_left fun t =>
        ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨_,l,t⟩)⟩
    · intro m
      obtain ⟨a,k⟩ := origin h (x := (v,.emp)) rfl
      refine ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨_,k,(dispatchExtra_eval ..).mpr ?_⟩)⟩
      exact m.imp_left fun t => (dispatch_eval ..).mpr ((dispatch_at h z).mp t)
  rw [eq]
  unfold f
  by_cases e : v = .unit
  · subst v
    have yes (b) := (dispatch_at h (some (flagRow b))).mpr
      (by rw [ite_eq_left rfl]; exact ⟨b,rfl⟩)
    simp only [yes,implies_true,and_true]
  · have no : ¬ ∀ b, observe (extend (fromInput dispatch) X) (some (flagRow b)) := by
      intro m
      have u := (dispatch_at h _).mp (m true)
      have w := (dispatch_at h _).mp (m false)
      simp only [e,ite_false] at u w
      have bad := u.trans w.symm
      simp [flagRow] at bad
    simp only [no,and_false,or_false]
    simp only [dispatch_at h,e,ite_false,or_self]

/-- The interpretation above cannot come from *any* suffix,
even if it is allowed to inspect its allocator. All the individual
entrance modes are safe and productive. -/
theorem dispatch_no_suffix :
    let P : Ctx Loc := fun r => ∃ v, AtRow (v,.emp) r
    let f := fromInput (Loc := Loc) dispatch
    let c := fromInput (Loc := Loc) (fun x => choose (dispatch x) (var x))
    Triple P f (fun _ => True) ∧ Triple P c (fun _ => True) ∧
      ¬ ∃ g, ∀ X, Sat (observe X) P → ∀ Q,
        (Sat (observe (extend c X)) Q ↔ Sat (observe (extend (f ;; g) X)) Q) := by
  intro P f c
  have safe (X) (p : Sat (observe X) P) :
      Sat (observe (extend f X)) (fun _ => True) ∧ Sat (observe (extend c X)) (fun _ => True) := by
    obtain ⟨r,h,v,e⟩ := p
    rw [(atRow_iff ..).mp e] at h
    have ok : ¬ observe (extend f X) none := by
      rw [show f = fromInput dispatch from rfl,dispatch_at h]
      split <;> simp
    have live : ∃ y, observe (extend f X) (some y) := by
      by_cases t : v = .unit
      · exact ⟨flagRow true,(dispatch_at h _).mpr (by rw [ite_eq_left t]; exact ⟨true,rfl⟩)⟩
      · exact ⟨(v,.emp),(dispatch_at h _).mpr (by rw [ite_eq_right t])⟩
    obtain ⟨y,u⟩ := live
    have co : ¬ observe (extend c X) none := by
      intro b
      rcases (dispatch_extra h _).mp b with m|⟨m,_⟩
      · exact ok m
      · cases m
    have hit : observe (extend c X) (some y) := (dispatch_extra h _).mpr (.inl u)
    exact ⟨⟨⟨_,y,u⟩,⟨ok,fun _ => Iff.rfl⟩,trivial⟩,⟨⟨_,y,hit⟩,⟨co,fun _ => Iff.rfl⟩,trivial⟩⟩
  refine ⟨fun X h => (safe X h).1,fun X h => (safe X h).2,?_⟩
  rintro ⟨g,decode⟩
  let a : Allocator Loc := .allFree
  have eq (v : Value Loc) : c (v,.emp) a = (f ;; g) (v,.emp) a := by
    let X : Collect Loc := fixed a (Group.one (v,.emp))
    have p : Sat (observe X) P := ⟨_,fixed_sees _ _,v,fun _ => Iff.rfl⟩
    obtain ⟨r,h,_⟩ := (safe X p).2
    obtain ⟨_,d,e⟩ := (decode _ p (· = r)).mp ⟨_,h,rfl⟩
    subst r
    rw [← observe_fixed_one c,← observe_fixed_one (f ;; g)]
    funext z; apply propext
    cases z with
    | none => exact iff_of_false h.safe d.safe
    | some y => exact (h.mem y).trans (d.mem y).symm
  have marker : c (.unit,.emp) a (some (.unit,.emp)) := (dispatchExtra_eval ..).mpr (.inr rfl)
  rw [eq] at marker
  obtain ⟨y,o,b⟩ := seq_normal.mp marker
  have i := (dispatch_eval ..).mp o
  rw [ite_eq_left rfl] at i
  obtain ⟨w,m⟩ := i
  cases Option.some.inj m
  have forced : c (flagRow w) a (some (.unit,.emp)) := by
    unfold flagRow
    rw [eq]
    exact seq_normal.mpr ⟨flagRow w,(dispatch_eval ..).mpr (by simp [flagRow]),b⟩
  have bad := (dispatchExtra_eval ..).mp forced
  simp [dispatch_eval] at bad

end HeapLang

end
end CSL
