import CSL.Steps
import CSL.Fiber

/-! A destructive batch counter. Each test fetches the remaining work
and decrements it. The final failed test leaves the closed marker -1.
A private cell counts successful claims and is released before return. -/
namespace CSL.Drain
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

def run : Comp Loc := fromInput fun p =>
  [heap| let: q := ref #0 in
    (while: (let: n := !p in p <- (n - #1) ;; (#0 < n)) do q <- (!q + #1)) ;;
    let: total := !q in Free q ;; total]

theorem program : Prog (run (Loc := Loc)) := fromInput_prog _

private def test (p : Value Loc) : Raw.Expr Loc :=
  Raw.letIn (Raw.load (Raw.val p)) fun v =>
    Raw.letIn (Raw.store (Raw.val p)
      (Raw.intOp (fun x y => .int (x-y)) (Raw.val v) (Raw.val (.int 1)))) fun _ =>
        Raw.intOp (fun x y => .bool (decide (x < y))) (Raw.val (.int 0)) (Raw.val v)

private def bump (q : Value Loc) : Raw.Expr Loc :=
  Raw.store (Raw.val q) (Raw.intOp (fun x y => .int (x+y))
    (Raw.load (Raw.val q)) (Raw.val (.int 1)))

private def finish (q : Value Loc) : Raw.Expr Loc :=
  Raw.letIn (Raw.load (Raw.val q)) fun n =>
    Raw.letIn (Raw.release (Raw.val q)) fun _ => Raw.val n

/-- The source preserves p across all tests and q across both nested binders.
This equation also fixes the order of the cleanup. -/
private theorem unfold_run (v : Value Loc) (h : Heap Loc) :
    run (v,h) = (Raw.letIn (Raw.ref (Raw.val (.int 0))) fun q =>
      Raw.letIn (Raw.whileDo (test v) (bump q)) fun _ => finish q).run (v,h) := rfl

private theorem test_eval {p : Loc} {h : Heap Loc} {i : Int} (e : h.get p = some (.int i))
    (v : Value Loc) (a : Allocator Loc) (z) :
    (test (.loc p)).run (v,h) a z ↔
      z = some (.bool (decide (0 < i)),h.put p (some (.int (i-1)))) := by
  unfold test
  rw [Raw.let_run,Raw.load_val,seq_single _ (read_hit e _ a)]
  simp only [input,Raw.intOp_int,Raw.seq_run,Raw.store_val]
  rw [seq_single (y := (.unit,h.put p (some (.int (i-1))))) _ (access_hit e _ _ a)]
  rfl

private theorem bump_eval {q : Loc} {h : Heap Loc} {i : Int} (e : h.get q = some (.int i))
    (v : Value Loc) (a : Allocator Loc) (z) :
    (bump (.loc q)).run (v,h) a z ↔ z = some (.unit,h.put q (some (.int (i+1)))) := by
  unfold bump Raw.store Raw.intOp
  rw [Raw.let_val,Raw.let_assoc,Raw.let_run,Raw.load_val,seq_single _ (read_hit e _ a)]
  simp only [input,Raw.let_val,Raw.call_val]
  exact access_hit e _ _ _ _

private def cells (p q : Loc) (n i : Int) : Heap Loc :=
  (Heap.cell p (.int n)).put q (some (.int i))

private theorem set_left {p q : Loc} (d : p ≠ q) (n i j : Int) :
    (cells p q n i).put p (some (.int j)) = cells p q j i := by
  apply Heap.ext; intro r
  by_cases a : r = p
  · subst r; simp [cells,Heap.get_other _ _ d]
  by_cases b : r = q
  · subst r; simp [cells,Heap.get_other _ _ d.symm]
  simp only [cells,Heap.cell,Heap.get_other _ _ a,Heap.get_other _ _ b]

private theorem count {p q : Loc} (d : p ≠ q) (n : Nat) (i : Int) (v : Value Loc)
    (a : Allocator Loc) (z) :
    (Raw.whileDo (test (.loc p)) (bump (.loc q))).run (v,cells p q n i) a z ↔
      z = some (.unit,cells p q (-1) (i+n)) := by
  induction n generalizing v i with
  | zero =>
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    have e : (cells p q 0 i).get p = some (.int 0) := by simp [cells,Heap.get_other _ _ d]
    rw [Raw.while_step _ (test_eval e v a)]
    simp [set_left d]
  | succ n ih =>
    have e : (cells p q (n+1 : Nat) i).get p = some (.int (n+1 : Nat)) := by
      simp [cells,Heap.get_other _ _ d]
    have pos : (0 : Int) < (n+1 : Nat) := by omega
    have eq : ((n+1 : Nat) : Int) - 1 = n := by omega
    rw [Raw.while_step _ (test_eval e v a),set_left d,eq,ite_eq_left (decide_eq_true pos)]
    have r : (cells p q n i).get q = some (.int i) := Heap.get_put ..
    rw [seq_single _ (bump_eval r _ a)]
    have g : (cells p q n i).put q (some (.int (i+1))) = cells p q n (i+1) := Heap.put_put ..
    rw [g,ih,show i + 1 + n = i + (n+1 : Nat) by omega]

private theorem finish_eval {p q : Loc} (d : p ≠ q) (i : Int) (a : Allocator Loc) (z) :
    (finish (.loc q)).run (.unit,cells p q (-1) i) a z ↔
      z = some (.int i,Heap.cell p (.int (-1))) := by
  have e : (cells p q (-1) i).get q = some (.int i) := Heap.get_put ..
  have miss : (Heap.cell p (.int (-1))).get q = none := Heap.get_other _ _ d.symm
  unfold finish
  rw [Raw.let_run,Raw.load_val,seq_single _ (read_hit e _ a)]
  simp only [input,Raw.seq_run,Raw.free_val]
  rw [seq_single (y := (.unit,(cells p q (-1) i).put q none)) _ (access_hit e _ _ a)]
  simp only [cells,Heap.put_put,Heap.put_same miss]
  rfl

/-- All possible fresh choices lead to the same full outcome. -/
theorem eval (p : Loc) (n : Nat) (a : Allocator Loc) (z) :
    run (.loc p,Heap.cell p (.int n)) a z ↔ z = some (.int n,Heap.cell p (.int (-1))) := by
  have work (q : Loc) (e : a.offers (Heap.cell p (.int n)) q) :
      (Raw.letIn (Raw.whileDo (test (.loc p)) (bump (.loc q)))
        fun _ => finish (.loc q)).run (.loc q,cells p q n 0) a z ↔
          z = some (.int n,Heap.cell p (.int (-1))) := by
    have d : p ≠ q := by
      rintro rfl; have := a.clear e; simp at this
    rw [Raw.seq_run,seq_single _ (count d n 0 _ a),Int.zero_add]
    exact finish_eval d _ _ _
  rw [unfold_run,Raw.let_run,Raw.ref_val,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,_,_,bad⟩ | ⟨_,⟨q,h,eq⟩,t⟩)
    · contradiction
    · cases Option.some.inj eq; exact (work q h).mp t
  · intro t
    obtain ⟨q,h⟩ := a.ready (Heap.cell p (.int n))
    exact .inr ⟨_,⟨q,h,rfl⟩,(work q h).mpr t⟩

theorem contract (p : Value Loc) (n : Nat) :
    Triple (Atom (fun v h => v = p ∧ pt p (.int n) h)) run
      (Atom (fun v h => v = .int n ∧ pt p (.int (-1)) h)) := by
  apply Triple.of_pt; rintro q rfl
  rw [atom_cell]
  exact Triple.point (eval q n)

theorem isolated (p : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (Atom (fun v h => v = p ∧ pt p (.int n) h)) R) run
      (Sep (Atom (fun v h => v = .int n ∧ pt p (.int (-1)) h)) R) :=
  (contract p n).independent program (tight_atom _) R

end
end CSL.Drain
