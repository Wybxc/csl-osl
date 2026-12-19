import CSL.Contracts
import CSL.Scratch
import CSL.Witness

/-! Ordinary triples can forget the identity of a temporary location.
This file keeps ownership facts separate from visible result tests. -/
namespace CSL
noncomputable section
variable {V : Type} [Space V] {x y : Row V} {f : Heap V} {c : Comp V}

/-- A convenient instance of ordinary frame. Only the input disjointness
is an obligation for the caller. -/
theorem Triple.frame_row (t : Triple (AtRow x) c (AtRow y)) (hc : Prog c)
    (d : x.2.disj f) : Triple (AtRow (attach x f)) c (AtRow (attach y f)) := by
  have image (z : Row V) : (Group.one z).image (fun w => attach w f) =
      Group.one (attach z f) := by
    apply Group.ext; intro w; simp [Group.image,Group.one]
  refine (t.frame hc (· = f)).consequence ?_ ?_
  · intro r a
    apply resource_fixed.mpr
    exact ⟨Group.one x,fun _ => Iff.rfl,by rintro _ rfl; exact d,
      ((atRow_iff ..).mp a).trans (image x).symm⟩
  · intro r a
    obtain ⟨s,b,_,e⟩ := resource_fixed.mp a
    apply (atRow_iff ..).mpr
    rw [e,(atRow_iff ..).mp b,image]

/-- Access to one cell rules out its return as the new location.
The proof uses an ordinary allocation contract and separation alone. -/
theorem Triple.alloc_avoids (p : Loc V) (old w v : V) :
    Triple (AtRow (v,Heap.cell p old)) (CSL.alloc w)
      (Upper (Atom (fun u h => u ≠ p.val ∧ hsep (pt u w) (pt p.val old) h))) := by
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
  have eq : q = p := Subtype.ext (e.trans a)
  subst q
  rcases d p with t|t <;> simp at t

/-- A temporary address may control the reply. Agreement is needed only
on addresses that can be fresh for this particular owned cell. -/
theorem Scratch.owned (p : Loc V) (old init w v out : V) (reply : V → V → V)
    (e : ∀ q : Loc V, q ≠ p → reply q.val w = out) :
    Triple (AtRow (v,Heap.cell p old)) (Scratch.run init w reply)
      (AtRow (out,Heap.cell p old)) := by
  unfold Scratch.run
  apply (Triple.alloc_avoids p old init v).bind
  rw [← upper_atRow (out,Heap.cell p old)]
  apply Triple.rows
  rintro ⟨u,h⟩ ⟨ne,l,f,d,b,⟨q,hq,hl⟩,hf⟩
  change q.val = u at hq
  change l = Heap.cell q init at hl
  change pt p.val old f at hf
  rw [pt_loc] at hf
  change h = l.join f at b
  subst u; subst h; subst l; subst f
  have distinct : q ≠ p := fun eq => ne (congrArg Subtype.val eq)
  have prog : Prog (Scratch.fill q.val w reply) :=
    .seq (.seq (.write _ _) (.read _)) (.input fun _ => .seq (.free _) (.constVal _))
  have t := (Scratch.fill_cell q init w reply).frame_row prog d
  simp only [attach,e q distinct,Heap.emp_join] at t
  change Triple _ _ (Upper (AtRow (out,Heap.cell p old)))
  rw [upper_atRow]
  exact t.dispatch

open Classical in
/-- The same test will be sensitive when p is dangling. -/
theorem Scratch.compare_owned (p : Loc V) (old init w v yes no : V) (R : HCtx V) :
    Triple (Sep (AtRow (v,Heap.cell p old)) R)
      (Scratch.run init w (fun q _ => if q = p.val then yes else no))
      (Sep (AtRow (no,Heap.cell p old)) R) := by
  have u := Scratch.owned p old init w v no (fun q _ => if q = p.val then yes else no)
    (fun _ h => ite_eq_right fun e => h (Subtype.ext e))
  exact u.independent (Scratch.program ..) (tight_atom _) R

end
end CSL
