import CSL.CommandInvoices

/-! Two implementations of one optional credit. The second one
stages the amount in a fresh record, reusing the invoice as the
temporary slot. Both consume the invoice even on a decline. -/
namespace CSL.Cmd.Invoices
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

def direct (θ : Fin 2 → Loc) : Cmd Loc :=
  let a := Value.loc (θ 0)
  let r := Value.loc (θ 1)
  [cmd| choose((*r := *r + *a),skip) ;; free(a)]

def staged (θ : Fin 2 → Loc) : Cmd Loc :=
  let a := Value.loc (θ 0)
  let r := Value.loc (θ 1)
  [cmd| *a := alloc(*a) ;; choose((*r := *r + **a),skip) ;; free(*a) ;; free(a)]

private theorem add (a r : Value Loc) (v k : Int) :
    Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k)))))
    [cmd| *r := *r + *a]
    (Upper (Atom (hsep (pt a (.int v)) (pt r (.int (k+v)))))) := by
  rw [hsep_comm,hsep_comm (pt a _) (pt r (.int (k+v)))]
  apply assign_upper
  intro h m
  have balance := load_cell m
  rw [hsep_comm] at m
  exact ⟨rfl,by simp [arith,balance,load_cell m]⟩

/-- Unconditional credit, with the same cleanup as the optional library. -/
theorem credit_direct (a r : Value Loc) (v k : Int) :
    Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k)))))
      [cmd| *r := *r + *a ;; free(a)] (Upper (Atom (pt r (.int (k+v))))) :=
  (add a r v k).bind (dispose_upper a (.int v) _)

theorem direct_spec : Source (direct (Loc := Loc)) ∧ Contract (direct (Loc := Loc)) := by
  constructor
  · unfold direct
    cmd_source
  intro θ v k a r
  exact ((add a r v k).either (skip_spec _)).bind
    ((dispose_upper a (.int v) _).plus (dispose_upper a (.int v) _))

private theorem close (a r : Value Loc) (v k : Int) :
    Triple (Upper (Atom (fun h => ∃ x,
      hsep (pt a x) (hsep (pt x (.int v)) (pt r (.int k))) h)))
      [cmd| free(*a) ;; free(a)] (Upper (Atom (pt r (.int k)))) := by
  apply upper_exists
  intro x
  rw [hsep_swap]
  refine (free_at x (.int v) _ (d := load (val a)) ?_).bind (dispose_upper a x _)
  intro h m
  rw [hsep_swap] at m
  exact load_cell m

private theorem add_copy (a r : Value Loc) (v k : Int) :
    let pending (b : Int) := Upper (Atom (fun h => ∃ x,
      hsep (pt a x) (hsep (pt x (.int v)) (pt r (.int b))) h))
    Triple (pending k) [cmd| *r := *r + **a] (pending (k+v)) := by
  apply upper_exists
  intro x
  suffices Triple (Upper (Atom (hsep (pt a x) (hsep (pt x (.int v)) (pt r (.int k))))))
      [cmd| *r := *r + **a]
      (Upper (Atom (hsep (pt a x) (hsep (pt x (.int v)) (pt r (.int (k+v))))))) from
    this.weaken (fun _ u => upper_atom.mpr fun _ m => ⟨x,upper_atom.mp u m⟩)
  simp only [hsep_comm (pt x _) (pt r _),hsep_swap (pt a _) (pt r _)]
  apply assign_upper
  intro h m
  have balance := load_cell m
  rw [hsep_swap] at m
  have handle := load_cell m
  rw [← hsep_assoc,hsep_comm] at m
  have amount : [operand| **a] h = some (.int v) := by
    rw [load,handle]
    exact load_cell m
  exact ⟨rfl,by simp [arith,balance,amount]⟩

theorem credit_staged (a r : Value Loc) (v k : Int) :
    Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k)))))
      [cmd| *a := alloc(*a) ;; *r := *r + **a ;; free(*a) ;; free(a)]
      (Upper (Atom (pt r (.int (k+v))))) := by
  have start := allocate a (.int v) (.int v) (pt r (.int k)) (e := [operand| *a])
    (fun _ m => load_cell m)
  exact start.bind ((add_copy a r v k).bind (close a r v (k+v)))

theorem staged_spec : Source (staged (Loc := Loc)) ∧ Contract (staged (Loc := Loc)) := by
  constructor
  · unfold staged
    cmd_source
  intro θ v k a r
  have start := allocate a (.int v) (.int v) (pt r (.int k)) (e := [operand| *a])
    (fun _ m => load_cell m)
  exact start.bind (((add_copy a r v k).either (skip_spec _)).bind
    ((close a r v (k+v)).plus (close a r v k)))

end
end CSL.Cmd.Invoices
