import CSL.PrivateFrame
import CSL.ScheduleFrames

/-! The scheduler compares a receipt with its private counter.
The library contract does not mention that counter. -/
namespace CSL.Schedule
open HeapLang Classical
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {job : Var → Expr Loc}

def checked (job : Var → Expr Loc) (p : Var) : Expr Loc :=
  [heap| let: r := {invoke job [heap| !p]} in if: r = p then {fault} else #()]

/-- Retain the pointer for the next test, after checking the receipt. -/
theorem checked_one (p : Value Loc) (i : Nat)
    (t : [csl| y : (v. v = .int i ∧ emp) ⊢ {job y} : Upper (_. emp)]) :
    [csl| x : (v. v = p ∧ p ↦ .int i) ⊢ {checked job x} ;; x :
      (v. v = p ∧ p ↦ .int i)] := by
  apply Triple.of_pt
  rintro q rfl
  rw [atom_cell]
  let p := Value.loc q
  let h := Heap.cell q (.int i)
  have guard : Triple (Upper (r. r ≠ p ∧ p ↦ .int i))
      (withParam (fun x r => [heap| (if: r = x then {fault} else #()) ;; x]) p)
      (AtRow (p,h)) := by
    apply Triple.image (fun _ => (p,h))
    · intro r m x e a z
      obtain ⟨ne,b⟩ := upper_atom.mp m e
      change x.1 ≠ p at ne
      rw [show p = Value.loc q from rfl,pt_loc] at b
      change x.2 = h at b
      change (Raw.letIn (Raw.ifThenElse (Raw.equal (Raw.val x.1) (Raw.val p))
        Raw.fault (Raw.val .unit)) fun _ => Raw.val p).run x a z ↔ _
      rw [Raw.equal,Raw.binary_val,decide_eq_false ne,Raw.if_bool,ite_eq_right (by decide),Raw.let_val]
      change z = some (p,x.2) ↔ _
      rw [b]
    · intro r _ y
      obtain ⟨x,e⟩ := r.live
      exact ⟨by rintro ⟨_,_,b⟩; exact b,fun b => ⟨x,e,b⟩⟩
  have call := (Triple.read p (.int i) p).bind (t.private_int p (.int i))
  rw [show p = Value.loc q from rfl,atom_cell] at call
  apply (call.bind guard).congr
  intro r m x e
  have eq : x = _ := (m x).mp e
  subst x
  change _ = (Raw.letIn (Raw.letIn _ _) fun _ => Raw.val p).run _
  rw [Raw.let_assoc]
  change _ = ((Raw.load (Raw.val p)).run ;; fromInput job ;; _) _
  rw [Raw.load_val]
  rfl


theorem checked_contract (p : Value Loc) (n : Nat)
    (service : ∀ i : Nat, i < n → [csl| y : (v. v = .int i ∧ emp) ⊢ {job y} : Upper (_. emp)]) :
    [csl| x : (v. v = p ∧ p ↦ .int n) ⊢ while: {claim x} do {checked job x} :
      UnitAtom (pt p (.int (-1)))] :=
  countdown (body := checked job) p n (fun i lt => checked_one p i (service i lt))

end
end CSL.Schedule
