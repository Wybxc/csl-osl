import CSL.CommandUpdate
import CSL.CommandSyntax

/-! Read-only operands are partial functions of one heap. The rules
below describe successful evaluation by ordinary heap predicates,
without attaching a separate context triple to any subexpression. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {h : Heap Loc}
  {t e f : Expr Loc} {v : Value Loc}

theorem load_iff :
    load e h = some v ↔ ∃ p, e h = some p ∧ hsep (pt p v) (fun _ => True) h := by
  constructor
  · intro m
    cases u : e h with
    | none => simp [load,u] at m
    | some p =>
      cases p with
      | loc q =>
        have get : h.get q = some v := by simpa [load,u] using m
        exact ⟨_,rfl,(cell_split q).mpr ⟨h.put q none,Heap.get_put ..,trivial,
          by rw [Heap.put_put,Heap.put_same get]⟩⟩
      | _ => simp [load,u] at m
  · rintro ⟨p,u,m⟩
    have r := load_cell m
    simpa only [load,val,u] using r

theorem arith_iff {op : Int → Int → Int} :
    arith op e f h = some v ↔
      ∃ i j, e h = some (.int i) ∧ f h = some (.int j) ∧ v = .int (op i j) := by
  cases l : e h with
  | none => simp [arith,l]
  | some x =>
    cases r : f h with
    | none => simp [arith,l,r]
    | some y => cases x <;> cases y <;> simp [arith,l,r,eq_comm]

theorem equal_iff :
    equal e f h = some v ↔
      ∃ x y, e h = some x ∧ f h = some y ∧ v = .bool (decide (x = y)) := by
  cases l : e h <;> cases r : f h <;> simp [equal,l,r,eq_comm]

theorem less_iff :
    less e f h = some v ↔
      ∃ i j, e h = some (.int i) ∧ f h = some (.int j) ∧ v = .bool (decide (i < j)) := by
  cases l : e h with
  | none => simp [less,l]
  | some x =>
    cases r : f h with
    | none => simp [less,l,r]
    | some y => cases x <;> cases y <;> simp [less,l,r,eq_comm]

theorem select_iff :
    select t e f h = some v ↔
      (t h = some (.bool true) ∧ e h = some v) ∨
      (t h = some (.bool false) ∧ f h = some v) := by
  cases b : t h with
  | none => simp [select,b]
  | some x =>
    cases x with
    | bool i => cases i <;> simp [select,b]
    | _ => simp [select,b]

/-- This equation holds even when the unselected branch would fault. -/
theorem store_select (d t e f : Expr Loc) :
    store d (select t e f) = branch t (store d e) (store d f) := by
  funext h a z
  apply propext
  cases b : t h with
  | none => simp [select,branch,b,store]
  | some x =>
    cases x with
    | bool i => cases i <;> simp [select,branch,b,store]
    | _ => simp [select,branch,b,store]

end
end CSL.Cmd
