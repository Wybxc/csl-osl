import CSL.CommandIndirect
import CSL.CommandSyntax
import CSL.CommandFootprint

/-! An entry pointer can be correct at the start and invalid after
the first assignment. The same two writes work if the descriptor
is separate. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

theorem two_writes_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| *p := 0 ;; *p := 1]) ∧
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| **p := 0 ;; **p := 1]) := by
  constructor <;> cmd_source

/-- The words in the destination cell need not be pointers. -/
theorem two_writes_separate (p q u : Value Loc) :
    Triple (Atom (hsep (pt p q) (pt q u)))
      [cmd| **p := 0 ;; **p := 1]
      (Atom (hsep (pt p q) (pt q (.int 1)))) := by
  have write (v : Value Loc) (n : Int) :
      Triple (Atom (hsep (pt p q) (pt q v))) [cmd| **p := #(Value.int n)]
        (Atom (hsep (pt p q) (pt q (.int n)))) := by
    have t := assign (pt p q) q v (.int n) (e := val (.int n)) (fun _ _ => rfl)
    rw [hsep_comm,hsep_comm (pt q (.int n))] at t
    apply t.congr
    intro s b h x
    funext a z
    simp only [store,slot,val,load_cell ((b h).mp x)]
  exact (write u 0).bind (write _ 1)

/-- Substitution by repeated reads can change a successful execution
to a fault even with a valid address in the sole entry cell. -/
theorem reread_alias (p : Loc) (a : Allocator Loc) :
    let q := Value.loc p
    let h := Heap.cell p q
    [operand| *q] h = some q ∧
    (∀ z, [cmd| *q := 0 ;; *q := 1] h a z ↔ z = some (Heap.cell p (.int 1))) ∧
    (∀ z, [cmd| **q := 0 ;; **q := 1] h a z ↔ z = none) := by
  intro q h
  refine ⟨Heap.get_cell _ _,?_,?_⟩ <;> intro z <;>
    simp [seq,extend_apply,Outcome.bind_mem,h,q,store,slot,val,load,Heap.cell]

end
end CSL.Cmd
