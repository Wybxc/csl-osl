import CSL.Counter
import CSL.Quota
import CSL.Queue
import CSL.Gate

/-! A delay is a natural number, never the numeric representation of
an address. A permanently parked ticket has no outcome. The countdown
returns the original ticket, so the result is a full conditional slice. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- A filter that faults off its domain reflects the domain check through
Bind. The prefix may use the very same hidden policy as the filter. -/
theorem bind_checked_iff {safe keep : Value Loc → HProp Loc} {f c : Comp Loc}
    {P Q : Ctx Loc}
    (e : ∀ x, row safe x → ∀ a z, c x a z ↔ row keep x ∧ z = some x)
    (invalid : ∀ x, ¬ row safe x → ∀ a, c x a none) :
    Triple P (f ;; c) Q ↔ Triple P f (Selected safe keep Q) := by
  rw [bind_select_iff e]
  refine ⟨fun t => ⟨t.reach.weaken ?_,t⟩,And.right⟩
  rintro _ ⟨X,u,h⟩
  obtain ⟨_,seenOut,_⟩ := t X u
  rw [extend_seq] at seenOut
  apply upper_atom.mpr
  intro x m
  obtain ⟨a,ha⟩ := origin h m
  exact Classical.byContradiction fun bad => step_safe seenOut ha (invalid x bad a)

namespace Queue
open HeapLang Classical

def redeem (v : Var) : Expr Loc :=
  [heap| if: v = #false then {diverge} else
    if: v < #0 then {fault} else
      let: p := ref v in (while: #0 < !p do p <- (!p - #1)) ;; Free p ;; v]

private theorem ticket_body (v : Value Loc) (h : Heap Loc) :
    fromInput redeem (v,h) =
      (Raw.ifThenElse (Raw.equal (Raw.val v) (Raw.val (.bool false))) Raw.diverge
        (Raw.ifThenElse (Raw.intOp (fun i j => .bool (decide (i < j)))
          (Raw.val v) (Raw.val (.int 0))) Raw.fault
          (Raw.letIn (Raw.ref (Raw.val v)) fun p =>
            Raw.letIn (Raw.whileDo
              (Raw.intOp (fun i j => .bool (decide (i < j))) (Raw.val (.int 0)) (Raw.load (Raw.val p)))
              (Raw.store (Raw.val p) (Raw.intOp (fun i j => .int (i - j))
                (Raw.load (Raw.val p)) (Raw.val (.int 1))))) fun _ =>
            Raw.letIn (Raw.release (Raw.val p)) fun _ => Raw.val v))).run (v,h) := rfl

/-- One step per tick, then a final effectful guard and a release. -/
theorem redeem_timer (n : Nat) :
    Triple (AtRow (state (timer n))) (fromInput (redeem (Loc := Loc))) (AtRow (state (timer n))) := by
  have body : Triple (AtRow (state (timer (Loc := Loc) n)))
      (alloc (timer n) ;; input fun p =>
        fromInput (fun x => whileDo (Counter.positive x) (Counter.spend x)) ;;
          (CSL.free p ;; constVal (timer n))) (AtRow (state (timer n))) := by
    apply (Triple.alloc _ _).bind
    rw [← upper_atRow]
    apply Triple.rows
    rintro ⟨v,h⟩ ⟨p,hp,hh⟩
    change v = .loc p at hp
    change h = Heap.cell p (timer n) at hh
    subst v h
    change Triple _ _ (Upper (AtRow (state (timer n))))
    rw [upper_atRow]
    apply Triple.dispatch
    have countdown : Triple (AtRow (Value.loc p,Heap.cell p (timer n)))
        (fromInput (fun x => whileDo (Counter.positive x) (Counter.spend x)))
        (AtRow (Value.unit,Heap.cell p (timer 0))) := by
      apply Triple.point
      intro a z
      have t := Counter.countdown_full n (Heap.get_cell p _) a z
      simpa only [Counter.positive,Counter.spend,timer,Heap.cell,Heap.put_put] using! t
    have release := Triple.free (.loc p) (timer 0) .unit
    rw [atom_cell,unit_emp] at release
    exact countdown.bind (release.bind (Triple.const _ _))
  apply body.congr
  intro r u x hx
  have hx : x = state (timer n) := (u x).mp hx
  subst x
  rw [state,ticket_body]
  simp only [timer,Raw.equal,Raw.binary_val,Raw.if_bool,reduceCtorEq,decide_false,
    Bool.false_eq_true,↓reduceIte,Raw.intOp_int,show ¬(n : Int) < 0 by omega,
    Raw.let_run,Raw.ref_val,Raw.free_val]
  rfl

theorem redeem_parked (h : Heap Loc) (a : Allocator Loc) (z) :
    ¬ fromInput redeem (parked,h) a z := by
  rw [ticket_body,Raw.equal,Raw.binary_val,Raw.if_bool,ite_eq_left (by simp [parked])]
  exact id

theorem redeem_invalid (v : Value Loc) (h : Heap Loc)
    (bad : ¬ (v = parked ∨ ∃ n, v = timer n)) (a : Allocator Loc) :
    fromInput redeem (v,h) a none := by
  have ne : v ≠ .bool false := fun e => bad (.inl e)
  rw [ticket_body,Raw.equal,Raw.binary_val,Raw.if_bool,ite_eq_right (by simpa using ne)]
  cases v with
  | int i =>
    cases i with
    | ofNat n => exact (bad (.inr ⟨n,rfl⟩)).elim
    | negSucc n =>
      rw [Raw.intOp_int,Raw.if_bool,ite_eq_left (by simp)]
      rfl
  | _ =>
    rw [Raw.intOp,Raw.let_val,Raw.let_val,Raw.if_let,Raw.let_run,seq_fault]
    left; rfl

/-- Exact preimage for the whole ticket check, for arbitrary context
assertions. The input heap of a parked ticket is unrestricted. -/
theorem redeem_iff {P Q : Ctx Loc} {k : Comp Loc} :
    Triple P (k ;; fromInput redeem) Q ↔
      Triple P k (Selected (fun v _ => v = parked ∨ ∃ n, v = timer n)
        (fun v _ => v ≠ parked) Q) := by
  apply bind_checked_iff
  · rintro ⟨v,h⟩ u a z
    change (v = parked ∨ ∃ n, v = timer n) at u
    change _ ↔ v ≠ parked ∧ _
    rcases u with rfl|⟨n,rfl⟩
    · simp only [redeem_parked,ne_eq,not_true_eq_false,false_and]
    · have e := (redeem_timer n).frame_row (fromInput_prog _) (Heap.emp_disj h)
      simp only [state,attach,Heap.emp_join] at e
      rw [e.at_point,and_iff_right (by simp [parked,timer])]
  · rintro ⟨v,h⟩ bad
    exact redeem_invalid v h bad

/-- The original planner contract also reclaims parked heaps. -/
theorem Planner.redeem {k : Comp Loc} (plan : Planner k) :
    Triple (UnitAtom emp) (k ;; fromInput Queue.redeem) (Upper (Atom fun _ => emp)) := by
  rw [unit_emp,redeem_iff]
  apply plan.schedule.weaken
  rintro r ⟨b,w⟩
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ?_,?_⟩
  · intro y hy
    rcases upper_atom.mp b hy with e | ⟨n,e⟩
    · exact .inl (congrArg Prod.fst e)
    · exact .inr ⟨n,congrArg Prod.fst e⟩
  · obtain ⟨y,hy,n,e⟩ := lower_upper_atom.mp w
    refine ⟨y,hy,?_⟩
    have e : y = state (timer n) := e
    subst y; change timer (Loc := Loc) n ≠ parked; simp [timer,parked]
  · intro t ht
    apply upper_atom.mpr
    intro x hx
    rcases upper_atom.mp b ((ht _).mp hx).1 with e | ⟨n,e⟩ <;> exact congrArg Prod.snd e

end Queue
end
end CSL
