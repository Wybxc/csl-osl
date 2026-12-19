import CSL.CommandRedeem
import CSL.CommandReplacement

/-! A materialized chain versus a countdown. The issue count cell
is reused as the link scratch space and as the payment handle. -/
namespace CSL.Cmd.Vouchers
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {act : Cmd Loc}
  (head p : Value Loc)

/-- Issue exactly the requested stock. Only then can the count
cell be repurposed as a scratch slot. -/
def materialize (head p : Value Loc) (act : Cmd Loc) : Cmd Loc :=
  [cmd| {issue head p} ;; *p := #() ;; {drain head p act}]

theorem materialize_program (pc : Program act) : Program (materialize head p act) :=
  .seq (.loop (.less (.val _) (.load (.val _))) (.seq
    (.alloc (.val _) (.load (.val _))) (.store (.val _) (.sub (.load (.val _)) (.val _)))))
    (.seq (.store (.val _) (.val _)) (drain_program head p pc))

theorem materialize_source {m : Nat} {work : (Fin m → Loc) → Cmd Loc}
    (src : Source work) (i j : Fin m) :
    Source (fun κ => materialize (.loc (κ i)) (.loc (κ j)) (work κ)) := by
  have use := drain_source src i j
  unfold materialize issue
  cmd_source

theorem materialize_spec (F : Int → HProp Loc) (v : Int) (pc : Program act)
    (one : ∀ k, ∀ ⦃h g⦄, F k h → F k g → h = g)
    (pay : ∀ k, Triple (Upper (Atom (hsep (pt p .unit) (F k)))) act
      (Upper (Atom (hsep (pt p .unit) (F (k+v)))))) (n : Nat) (k : Int) :
    Triple (Upper (Atom (hsep (pt head .unit) (hsep (pt p (.int n)) (F k)))))
      (materialize head p act)
      (SumOf fun j : Fin (n+1) => Atom
        (hsep (pt head .unit) (hsep (pt p .unit) (F (k + j.val * v))))) := by
  have build := frame (issue_spec head p n 0)
    (.loop (.less (.val _) (.load (.val _))) (.seq
      (.alloc (.val _) (.load (.val _))) (.store (.val _) (.sub (.load (.val _)) (.val _)))))
    (F k)
  simp only [resource_upper_atom,Nat.zero_add,hsep_assoc] at build
  refine build.bind (Triple.bind ?_ (drain_spec head p F v pc one pay n k))
  rw [hsep_swap,hsep_swap (stock _ _) (pt p .unit)]
  apply assign_upper
  exact fun _ _ => ⟨rfl,rfl⟩

/-- An alternative implementation skips the chain altogether. The
action here does not own the count cell. -/
def counter (p : Value Loc) (act : Cmd Loc) : Cmd Loc := [cmd|
  (while: 0 < *p do (*p := *p - 1 ;; choose({act},skip))) ;;
  *p := #()]

theorem counter_program (pc : Program act) : Program (counter p act) :=
  .seq (.loop (.less (.val _) (.load (.val _))) (.seq
    (.store (.val _) (.sub (.load (.val _)) (.val _))) (pc.either .skip)))
    (.store (.val _) (.val _))

theorem counter_source {m : Nat} {work : (Fin m → Loc) → Cmd Loc}
    (src : Source work) (i : Fin m) :
    Source (fun κ => counter (.loc (κ i)) (work κ)) := by
  unfold counter
  cmd_source

/-- Without a materialized chain the count cell cannot also be the
working slot during a payment. The action has a smaller footprint. -/
theorem counter_spec (F : Int → HProp Loc) (v : Int) (pc : Program act)
    (one : ∀ k, ∀ ⦃h g⦄, F k h → F k g → h = g)
    (pay : ∀ k, Triple (Upper (Atom (F k))) act (Upper (Atom (F (k+v)))))
    (n : Nat) (k : Int) :
    Triple (Upper (Atom (hsep (pt p (.int n)) (F k)))) (counter p act)
      (SumOf fun j : Fin (n+1) => Atom (hsep (pt p .unit) (F (k + j.val * v)))) := by
  let state := fun (i : Nat) j => Upper (Atom (hsep (pt p (.int i)) (F j)))
  have test (i j) : state i j ⊢ᶜ Upper (Atom (fun h =>
      [operand| 0 < *p] h = some (.bool (decide (i ≠ 0))))) := by
    intro u a
    apply upper_atom.mpr
    intro h x
    cases i <;> simp [less,val,load_cell (upper_atom.mp a x)]
  have step (i j) : Triple (state (i+1) j)
      [cmd| *p := *p - 1 ;; choose({act},skip)] (Plus (state i (j+v)) (state i j)) := by
    have credit := frame (pay j) pc (pt p (.int i))
    rw [resource_upper_atom,resource_upper_atom,hsep_comm _ (pt p _),
      hsep_comm _ (pt p _)] at credit
    refine Triple.bind ?_ (credit.either (skip_spec _))
    apply assign_upper
    intro h m
    exact ⟨rfl,by simp [sub,arith,val,load_cell m]⟩
  refine (counted_loop state (fun j => hsep (pt p (.int 0)) (F j)) v test
    (fun j => upper_unique (cell_unique _ _ (one j))) step n k).bind ?_
  apply Triple.sumOf
  intro i
  exact assign _ p (.int 0) .unit (fun _ _ => rfl)

end
end CSL.Cmd.Vouchers
