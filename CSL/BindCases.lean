import CSL.BindRecovery
import CSL.Witness
import CSL.HeapSyntax

/-! Three separate questions about a value-by-value let rule:
can a cut be found, does the common conclusion survive merging, and
do fixed-argument contracts distinguish an empty answer from a fault? -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

theorem let_right_unit (e : Expr Loc) :
    (letIn e fun x => var x).run = e.run := by
  funext y
  change (e.run y >>= pure) = e.run y
  rw [bind_pure]

namespace BindCases

def coin : Expr Loc := choose [heap| #0] [heap| #1]

/-- Both actual witnesses are required. Extra results must have empty heaps. -/
def both : Ctx Loc :=
  Both (Upper (Atom fun _ => emp))
    (Lower (Atom fun v h => (v = .int 0 ∨ v = .int 1) ∧ emp h))

theorem coin_rows :
    Triple (UnitAtom (Loc := Loc) emp) coin.run
      (Plus (AtRow (.int 0,Heap.emp)) (AtRow (.int 1,Heap.emp))) := by
  rw [coin,choose_run,unit_emp]
  exact (Triple.const _ _).either (Triple.const _ _)

private theorem rows_both :
    Plus (AtRow (Value.int (Loc := Loc) 0,Heap.emp)) (AtRow (.int 1,Heap.emp)) ⊢ᶜ both := by
  rw [plus_rows]
  intro r h
  refine ⟨upper_atom.mpr ?_,lower_atom.mpr ⟨⟨(.int 0,.emp),.inl rfl,rfl⟩,?_⟩⟩
  · intro x m
    rcases (h x).mp m with e|e <;> exact congrArg Prod.snd e
  · rintro ⟨v,g⟩ ⟨e,u⟩
    apply (h _).mpr
    rcases e with e|e
    · exact .inl (Prod.ext e u)
    · exact .inr (Prod.ext e u)

theorem coin_both : Triple (UnitAtom (Loc := Loc) emp) coin.run both :=
  coin_rows.weaken rows_both

private theorem coin_split : Triple (UnitAtom (Loc := Loc) emp) coin.run
    (SumOf fun b : Bool => Atom fun u h => u = cond b (.int 0) (.int 1) ∧ emp h) := by
  let v (b : Bool) : Value Loc := cond b (.int 0) (.int 1)
  apply coin_rows.weaken
  rintro r ⟨s,e,a⟩
  refine ⟨s,e,?_⟩
  intro b x
  have w : AtRow (v b,Heap.emp) (s b) := by cases b; exact a false; exact a true
  rw [w x]
  exact Prod.ext_iff

/-- The two per-argument postconditions can be different. Their sum
delivers both answers for the actual lexical let. -/
theorem identity_by_sum :
    Triple (UnitAtom (Loc := Loc) emp) [heap| let: x := {coin} in x].run both := by
  let v (b : Bool) : Value Loc := cond b (.int 0) (.int 1)
  let D (b : Bool) : Ctx Loc := AtRow (v b,Heap.emp)
  change Triple _ (coin.run ;; ret id) _
  refine Triple.bind_fixed (D := D) v (fun _ => emp) coin_split ?_ ?_
  · intro b
    rw [unit_emp]
    apply Triple.point
    intro a z
    change ((pure (v b,Heap.emp) >>= pure) : Collect Loc) a z ↔ _
    rw [bind_pure]; rfl
  · intro r m
    apply rows_both
    obtain ⟨s,e,h⟩ := m
    refine ⟨s,e,?_⟩
    intro b; cases b; exact h false; exact h true

private theorem on_coin {M : Ctx Loc} (t : Triple (UnitAtom emp) coin.run M) :
    M ((Group.one (.int 0,Heap.emp)).union (Group.one (.int 1,Heap.emp))) := by
  obtain ⟨r,d,m⟩ := t.test .allFree (.unit,Heap.emp) (by rw [unit_emp]; exact fun _ => Iff.rfl)
  have eq : (Group.one (Value.int (Loc := Loc) 0,Heap.emp)).union
      (Group.one (.int 1,Heap.emp)) = r := by
    apply Group.ext; intro y
    rw [← d.mem,coin,choose_run,either_eval]
    change y = _ ∨ y = _ ↔ some y = some _ ∨ some y = some _
    simp only [Option.some.injEq]
  rw [eq]; exact m

/-- Even arbitrary semantic slice assertions cannot establish the same
two-witness lower bound separately at each result value. -/
theorem no_common_cut :
    ¬ ∃ M : Value Loc → Ctx Loc,
      Triple (UnitAtom emp) coin.run (AllOf fun v => Cond (fun w _ => w = v) (M v)) ∧
      ∀ v, Triple (M v) (constVal v) both := by
  rintro ⟨M,t,u⟩
  have at0 : M (.int 0) (Group.one (.int 0,Heap.emp)) := by
    apply on_coin t (.int 0)
    intro x
    change x = _ ↔ (x = _ ∨ x = _) ∧ x.1 = _
    constructor
    · rintro rfl; exact ⟨.inl rfl,rfl⟩
    · rintro ⟨rfl|rfl,h⟩
      · rfl
      · cases h
  have out : both (Group.one (Value.int (Loc := Loc) 0,Heap.emp)) :=
    (u (.int 0)).force .allFree at0 (fun _ => Iff.rfl)
  have bad : (Value.int (Loc := Loc) 1,Heap.emp) = (.int 0,Heap.emp) :=
    (lower_atom.mp out.2).2 _ ⟨.inr rfl,rfl⟩
  cases bad

/-- In particular even a family of unrestricted heap-group predicates
on the actual fibers, with a unit-input call at each v, cannot work. -/
theorem no_heap_cut :
    ¬ ∃ H : Value Loc → HCtx Loc,
      Triple (UnitAtom emp) coin.run
        (fun r => ∀ v (s : Group (Heap Loc)), (∀ h, s.has h ↔ r.has (v,h)) → H v s) ∧
      ∀ v, Triple (Sep (UnitAtom emp) (H v)) (constVal v) both := by
  rintro ⟨H,t,u⟩
  apply no_common_cut (Loc := Loc)
  refine ⟨fun v r => H v (r.image Prod.snd),t.weaken ?_,fun v =>
    (Triple.heap_input (H v) (fun _ _ _ => rfl)).mp (u v)⟩
  intro r q v s e
  apply q v
  intro h; constructor
  · rintro ⟨⟨w,g⟩,m,rfl⟩
    obtain ⟨a,b⟩ := (e (w,h)).mp m
    change w = v at b
    exact b ▸ a
  · exact fun m => ⟨(v,h),(e _).mpr ⟨m,rfl⟩,rfl⟩

/-- Identical postconditions cannot in general be reused after merging.
Each fixed call has a shared answer. The whole let has two answers. -/
theorem common_not_sound :
    (∀ v : Value Loc, Triple (UnitAtom emp) (constVal v)
      (Alt fun w => AtRow (w,Heap.emp))) ∧
    ¬ Triple (UnitAtom (Loc := Loc) emp) [heap| let: x := {coin} in x].run
      (Alt fun w => AtRow (w,Heap.emp)) := by
  constructor
  · intro v
    rw [unit_emp]
    exact (Triple.const _ v).weaken fun _ h => ⟨v,h⟩
  · rw [let_right_unit]
    intro t
    obtain ⟨w,h⟩ := on_coin t
    have zero : (Value.int (Loc := Loc) 0,Heap.emp) = (w,Heap.emp) :=
      (h _).mp (.inl rfl)
    have one : (Value.int (Loc := Loc) 1,Heap.emp) = (w,Heap.emp) :=
      (h _).mp (.inr rfl)
    cases zero.trans one.symm

open Classical

/-- Only the behavior off zero differs: safe silence versus failure. -/
def checkZero (fail : Bool) : Comp Loc :=
  fromInput fun x => [heap| if: x = #0 then #0 else {if fail then fault else diverge}]

theorem checkZero_code (fail : Bool) :
    ([heap| let: x := {coin} in
      if: x = #0 then #0 else {if fail then fault else diverge}] : Expr Loc).run =
        coin.run ;; checkZero fail := by cases fail <;> rfl

theorem checkZero_eval (fail : Bool) (x : Row Loc) (a : Allocator Loc) (z) :
    checkZero fail x a z ↔
      if x.1 = .int 0 then z = some (.int 0,x.2) else fail = true ∧ z = none := by
  have e : checkZero fail x =
      (Raw.ifThenElse (Raw.equal (Raw.val x.1) (Raw.val (.int 0))) (Raw.val (.int 0))
        (if fail then Raw.fault else Raw.diverge)).run x := by cases fail <;> rfl
  rw [e,Raw.equal,Raw.binary_val,Raw.if_bool]
  by_cases k : x.1 = .int 0
  · simp only [k,decide_true,ite_true]; rfl
  · simp only [k,decide_false,ite_false]
    cases fail
    · simp; exact fun h => h
    · simp; rfl

theorem fixed_zero (v : Value Loc) (fail : Bool) (x : Row Loc) (a : Allocator Loc) (z) :
    (constVal v ;; checkZero fail) x a z ↔
      if v = .int 0 then z = some (.int 0,x.2) else fail = true ∧ z = none := by
  change ((pure (v,x.2) >>= checkZero fail) : Collect Loc) a z ↔ _
  rw [pure_bind]
  exact checkZero_eval ..

private theorem no_return (v : Value Loc) (ne : v ≠ .int 0) (fail : Bool)
    {P Q : Ctx Loc} (t : Triple P (constVal v ;; checkZero fail) Q) {r} (u : P r) : False := by
  obtain ⟨s,o,_⟩ := t.run (spread_sees r) u
  obtain ⟨y,m⟩ := s.live
  obtain ⟨a,x,_,h⟩ := (exit_iff o y).mp m
  simp [fixed_zero,ne] at h

/-- All preconditions and all postconditions, even with arbitrary heaps. -/
theorem same_fixed_theory (v : Value Loc) (P Q : Ctx Loc) :
    Triple P (constVal v ;; checkZero false) Q ↔
      Triple P (constVal v ;; checkZero true) Q := by
  by_cases u : v = .int 0
  · have e : constVal v ;; checkZero false = constVal v ;; checkZero true := by
      funext x a z; apply propext
      simp [fixed_zero,u]
    rw [e]
  · constructor <;> rintro t _ ⟨r,_,p⟩ <;> exact (no_return v u _ t p).elim

theorem after_coin (fail : Bool) (x : Row Loc) (a : Allocator Loc) (z) :
    (coin.run ;; checkZero fail) x a z ↔
      z = some (.int 0,x.2) ∨ fail = true ∧ z = none := by
  rw [coin,choose_run,seq,extend_apply,Outcome.bind_mem]
  have coin' (t) : either [heap| #0].run [heap| #1].run x a t ↔
      t = some (.int 0,x.2) ∨ t = some (.int 1,x.2) := either_eval ..
  simp only [coin',reduceCtorEq,or_self,and_false,false_or,Option.some.injEq,
    or_and_right,exists_or,exists_eq_left,checkZero_eval]
  simp

theorem after_coin_differs :
    Triple (UnitAtom (Loc := Loc) emp) (coin.run ;; checkZero false) (AtRow (.int 0,.emp)) ∧
    ¬ Triple (UnitAtom (Loc := Loc) emp) (coin.run ;; checkZero true) (fun _ => True) := by
  rw [unit_emp]
  constructor
  · apply Triple.point
    intro a z; simp [after_coin]
  · intro t
    obtain ⟨_,h,_⟩ := t.test .allFree (.unit,.emp) (fun _ => Iff.rfl)
    exact h.safe ((after_coin ..).mpr (.inr ⟨rfl,rfl⟩))

theorem blind_checkZero (fail : Bool) : Blind (checkZero (Loc := Loc) fail) := by
  intro x a b; funext z; apply propext
  rw [checkZero_eval,checkZero_eval]

theorem group_cut_exists :
    HasCut (UnitAtom (Loc := Loc) emp) coin.run (checkZero false) (AtRow (.int 0,.emp)) :=
  after_coin_differs.1.cut_of_blind (blind_checkZero false)

/-- Thus the public group cut exists, while even different ordinary
postconditions for the two fixed calls cannot be combined. -/
theorem missing_fiber :
    ¬ ∃ D : Bool → Ctx Loc,
      ∀ b : Bool, Triple (UnitAtom emp)
        (constVal (if b then .int 1 else .int 0) ;; checkZero false) (D b) := by
  rintro ⟨D,t⟩
  have e : UnitAtom (Loc := Loc) emp (Group.one (.unit,.emp)) := by
    rw [unit_emp]; exact fun _ => Iff.rfl
  exact no_return (.int 1) (by intro h; cases h) false (t true) e

open CSL.Bind

private def answer : Row Loc := (.pair .unit (.int 0),.emp)

private theorem fallback_zero :
    Triple (UnitAtom (Loc := Loc) emp) (withFallback (constVal (.int 0) ;; checkZero false))
      (Plus (UnitAtom emp) (AtRow answer)) := by
  rw [unit_emp]
  apply Triple.either
  · exact Triple.const _ _
  · have zero : Triple (AtRow (Value.unit (Loc := Loc),.emp)) (constVal (.int 0) ;; checkZero false)
        (AtRow (.int 0,.emp)) := by
      apply Triple.point; intro a z; simp [fixed_zero]
    exact zero.bind (Triple.point fun _ _ => Iff.rfl)

theorem fallback_one :
    Triple (UnitAtom (Loc := Loc) emp) (withFallback (constVal (.int 1) ;; checkZero false))
      (UnitAtom emp) ∧
    ¬ Triple (UnitAtom (Loc := Loc) emp) (withFallback (constVal (.int 1) ;; checkZero true))
      (fun _ => True) := by
  rw [unit_emp]
  constructor
  · apply Triple.point; intro a z; simp [fallback_eval,fixed_zero]
  · intro t
    obtain ⟨_,h,_⟩ := t.test .allFree (.unit,.emp) (fun _ => Iff.rfl)
    apply h.safe; simp [fallback_eval,fixed_zero]

private theorem unpack_coin :
    Triple (Plus (Plus (UnitAtom emp) (AtRow answer)) (UnitAtom emp))
      unpack (AtRow (Value.int (Loc := Loc) 0,.emp)) := by
  rw [unit_emp]
  rintro X ⟨r,h,u⟩
  obtain ⟨s,t,rfl,b,c⟩ := plus_iff.mp u
  obtain ⟨s,v,rfl,i,j⟩ := plus_iff.mp b
  rw [atRow_iff] at i j c
  subst s; subst v; subst t
  refine ⟨Group.one _,sees_extend h ?_ ?_,fun _ => Iff.rfl⟩
  · intro a x m bad
    rcases seen h m with (rfl|rfl)|rfl <;> simp [unpack_eval,answer] at bad
  · intro y; constructor
    · rintro rfl
      obtain ⟨a,q⟩ := origin h (x := answer) (.inl (.inr rfl))
      exact ⟨a,_,q,(unpack_eval ..).mpr rfl⟩
    · rintro ⟨a,x,m,z⟩
      rcases seen h m with (rfl|rfl)|rfl <;> simp [unpack_eval,answer] at z
      exact z

/-- A completely specified proof through the two fixed contracts.
The branch at one contributes no genuine answer. -/
theorem recovered :
    Triple (UnitAtom (Loc := Loc) emp) (coin.run ;; checkZero false) (AtRow (.int 0,.emp)) := by
  let B (b : Bool) : Ctx Loc :=
    cond b (Plus (UnitAtom emp) (AtRow answer)) (UnitAtom emp)
  apply via_fallback (B := B) (fun b => cond b (.int 0) (.int 1)) (fun _ => emp) coin_split
  · intro b; cases b
    · exact fallback_one.1
    · exact fallback_zero
  · exact unpack_coin

end BindCases
end
end CSL.HeapLang
