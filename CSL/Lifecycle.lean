import CSL.Contracts
import CSL.Scratch
import CSL.Witness

/-! Ordinary triples can forget the identity of a temporary location.
This file keeps ownership facts separate from visible result tests. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- Access to one cell rules out its return as the new location.
The proof uses an ordinary allocation contract and separation alone. -/
theorem Triple.alloc_avoids (p old w v : Value Loc) :
    Triple (Atom (fun u h => u = v ∧ pt p old h)) (CSL.alloc w)
      (Upper (Atom (fun u h => u ≠ p ∧ hsep (pt u w) (pt p old) h))) := by
  apply Triple.of_pt; rintro p rfl
  rw [pt_loc]
  have call := ((Triple.alloc w v).frame (.alloc w) (· = Heap.cell p old)).strengthen
    (attach_empty v (Heap.cell p old))
  rw [resource_upper_atom] at call
  apply call.weaken
  intro r b; apply upper_atom.mpr
  intro x hx
  have h := upper_atom.mp b hx
  refine ⟨?_,h⟩
  obtain ⟨l,f,d,_,⟨q,e,k⟩,g⟩ := h
  change l = Heap.cell q w at k
  change f = Heap.cell p old at g
  subst l; subst f
  intro a
  have eq : q = p := Value.loc.inj (e.symm.trans a)
  subst q
  rcases d p with t|t <;> simp at t

/-- A temporary address may control the reply. Agreement is needed only
on addresses that can be fresh for this particular owned cell. -/
theorem Scratch.owned (p old init w v out : Value Loc) (reply : Value Loc → Value Loc → Value Loc)
    (e : ∀ q, Value.loc q ≠ p → reply (.loc q) w = out) :
    Triple (Atom (fun u h => u = v ∧ pt p old h)) (Scratch.run init w reply)
      (Atom (fun u h => u = out ∧ pt p old h)) := by
  apply Triple.of_pt; rintro p rfl
  rw [atom_cell]
  unfold Scratch.run
  have a := Triple.alloc_avoids (Value.loc p) old init v
  rw [atom_cell] at a
  apply a.bind
  rw [← upper_atRow (out,Heap.cell p old)]
  apply Triple.rows
  rintro ⟨u,h⟩ ⟨ne,l,f,d,b,⟨q,hq,hl⟩,hf⟩
  change u = Value.loc q at hq
  change l = Heap.cell q init at hl
  change pt (Value.loc p) old f at hf
  rw [pt_loc] at hf
  change h = l.join f at b
  subst u; subst h; subst l; subst f
  have prog : Prog (Scratch.fill (Value.loc q) w reply) :=
    .seq (.seq (.write _ _) (.read _)) (.input fun _ => .seq (.free _) (.constVal _))
  have fill := Scratch.fill_cell (Value.loc q) init w reply
  rw [atom_cell] at fill
  have t := fill.frame_row prog d
  simp only [attach,e q ne,Heap.emp_join] at t
  change Triple _ _ (Upper (AtRow (out,Heap.cell p old)))
  rw [upper_atRow]
  exact t.dispatch

open Classical in
/-- The same test will be sensitive when p is dangling. -/
theorem Scratch.compare_owned (p old init w v yes no : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Atom (fun u h => u = v ∧ pt p old h)) R)
      (Scratch.run init w (fun q _ => if q = p then yes else no))
      (Sep (Atom (fun u h => u = no ∧ pt p old h)) R) := by
  have u := Scratch.owned p old init w v no (fun q _ => if q = p then yes else no)
    (fun _ h => ite_eq_right h)
  exact u.independent (Scratch.program ..) (tight_atom _) R

open Classical in
/-- Comparing a freshly allocated address with a non-address is safe.
Dereferencing that same non-address would fault. -/
theorem Scratch.compare_invalid {p : Value Loc} (bad : ¬ ∃ q, p = .loc q)
    (init w v yes no : Value Loc) (R : HCtx Loc) :
    Triple (Sep (AtRow (v,Heap.emp)) R)
      (Scratch.run init w (fun q _ => if q = p then yes else no))
      (Sep (AtRow (no,Heap.emp)) R) := by
  have t : Triple (AtRow (v,Heap.emp))
      (Scratch.run init w (fun q _ => if q = p then yes else no))
      (Upper (AtRow (no,Heap.emp))) := by
    apply Scratch.contract
    intro q
    have ne : (Value.loc q) ≠ p := fun eq => bad ⟨q,eq.symm⟩
    rw [ite_eq_right ne]
  rw [upper_atRow] at t
  exact t.independent (Scratch.program ..) (tight_atom _) R

end
end CSL
