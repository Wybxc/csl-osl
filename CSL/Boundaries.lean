import CSL.PolicyPairs
import CSL.QueueCases

/-! Negative tests for tempting relaxations. The value-dependent action
below exists only in this counterexample namespace. -/
namespace CSL.Counterexample
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- The hypothetical rule would require the side cell to store the *current*
value at both ends. The actual pure-heap resource action does not do this. -/
def linked (p : Loc) (P : Ctx Loc) : Ctx Loc := fun r =>
  ∃ s Z, Splits (fun _ => True) Z r s ∧ P s ∧
    ∀ ⦃x f⦄, Z x f → f = Heap.cell p x.1

theorem linked_one (p : Loc) (v : Value Loc) :
    linked p (AtRow (v,Heap.emp)) (Group.one (v,Heap.cell p v)) := by
  refine ⟨Group.one (v,Heap.emp),fun x f => x = (v,Heap.emp) ∧ f = Heap.cell p v,
    ⟨?_,?_,?_⟩,fun _ => Iff.rfl,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩; exact ⟨Heap.emp_disj _,trivial⟩
  · intro z; constructor
    · rintro rfl; exact ⟨_,_,⟨rfl,rfl⟩,by simp [attach]⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,rfl⟩; simp [Group.one,attach]
  · intro x; simp [Group.one]
  · rintro _ _ ⟨rfl,rfl⟩; rfl

theorem value_frame_fails (p : Loc) {v w : Value Loc} (ne : v ≠ w) :
    Prog (constVal w) ∧ Triple (AtRow (v,Heap.emp)) (constVal w) (AtRow (w,Heap.emp)) ∧
    ¬ Triple (linked p (AtRow (v,Heap.emp))) (constVal w)
      (linked p (AtRow (w,Heap.emp))) := by
  refine ⟨.constVal _,Triple.const _ _,?_⟩
  intro t
  obtain ⟨s,Z,d,q,g⟩ := t.force (y := (w,Heap.cell p v)) Allocator.allFree
    (linked_one p v) (fun _ => Iff.rfl)
  obtain ⟨x,f,h,e⟩ := (d.whole (w,Heap.cell p v)).mp rfl
  have a : x = (w,Heap.emp) := (q x).mp ((d.part x).mpr ⟨f,h⟩)
  have b := g h
  subst x; subst f
  have u := congrArg (fun z : Row Loc => z.2.get p) e
  simp [attach] at u
  exact ne u

def clear : Comp Loc := fun x => pure (x.1,Heap.emp)

theorem unrestricted_frame_fails (p : Loc) (v : Value Loc) :
    ¬ Prog (clear (Loc := Loc)) ∧
    Triple (AtRow (v,Heap.emp)) clear (AtRow (v,Heap.emp)) ∧
    ¬ Triple (Resource (pt (Value.loc p) v) (AtRow (v,Heap.emp))) clear
        (Resource (pt (Value.loc p) v) (AtRow (v,Heap.emp))) := by
  rw [pt_loc]
  refine ⟨clear_not_prog p v,Triple.point (fun _ _ => Iff.rfl),?_⟩
  intro t
  have initial := attach_empty v (Heap.cell p v) (r := Group.one (v,Heap.cell p v))
    (fun _ => Iff.rfl)
  have final := t.force (y := (v,Heap.emp)) Allocator.allFree initial (fun _ => Iff.rfl)
  obtain ⟨s,m,_,e⟩ := resource_fixed.mp final
  rw [(atRow_iff ..).mp m] at e
  have u : (Group.one (v,Heap.emp)).has (v,Heap.cell p v) := by
    rw [e]; exact ⟨_,rfl,by simp [attach]⟩
  have b := congrArg (fun z : Row Loc => z.2.get p)
    (show (v,Heap.cell p v) = (v,Heap.emp) from u)
  simp at b

/-- One returning branch does not hide a fault in a different branch. -/
theorem mixed_fault (p : Loc) (v : Value Loc) (Q : Ctx Loc) :
    let k := either (constVal v) (read (Value.loc p))
    Prog k ∧
    (∀ a, k (v,Heap.emp) a (some (v,Heap.emp)) ∧ k (v,Heap.emp) a none) ∧
    ¬ Triple (AtRow (v,Heap.emp)) k Q := by
  intro k
  have hit (a) : k (v,Heap.emp) a (some (v,Heap.emp)) ∧ k (v,Heap.emp) a none :=
    ⟨⟨true,rfl⟩,⟨false,(access_missing (Heap.get_emp p) (fun w => (w,some w)) v a none).mpr rfl⟩⟩
  refine ⟨.either (.constVal _) (.read _),hit,?_⟩
  intro t
  obtain ⟨_,s,_⟩ := t.test Allocator.allFree (v,Heap.emp) (fun _ => Iff.rfl)
  exact s.safe (hit _).2

open Queue Receipt in
theorem upper_alone_fails :
    Triple (batch (Loc := Loc)) (waitFor instant) (AtRow (state ready)) ∧
    ¬ Triple (Upper (batch (Loc := Loc))) (waitFor instant) (Upper (AtRow (state ready))) := by
  refine ⟨instant_ok.wait,?_⟩
  intro t
  have p : Upper (batch (Loc := Loc)) (Group.one (state parked)) :=
    ⟨jobs,fun _ h => .inr h,two_jobs⟩
  obtain ⟨y,h⟩ := t.progress Allocator.allFree p
  exact parked_forever _ _ _ h

/-- Two different decompositions of the *same* two-cell heap can justify
separate bounds. Both local assertions even have a common model, the empty
heap. No single admissible split of this whole row satisfies both. -/
theorem different_splits {p q : Loc} (ne : p ≠ q) (v : Value Loc) :
    let F : HProp Loc := fun h => pt (Value.loc p) v h ∨ pt (Value.loc q) v h
    let A := Upper (Atom (fun _ h => emp h ∨ pt (Value.loc p) v h))
    let B := Upper (Atom (fun _ h => emp h ∨ pt (Value.loc q) v h))
    let r := Group.one (v,(Heap.cell p v).join (Heap.cell q v))
    (∃ s, Both A (Lower B) s) ∧
      Both (Resource F A) (Lower (Resource F B)) r ∧ ¬ Resource F (Both A (Lower B)) r := by
  rw [pt_loc,pt_loc]
  intro F A B r
  have sep := cell_disjoint ne v v
  have miss {a b : Loc} (d : a ≠ b) : (Heap.cell b v).get a = none :=
    Heap.get_other Heap.emp _ d
  have same : Both A B (Group.one (v,Heap.emp)) := by
    constructor <;> apply upper_atom.mpr <;> rintro _ rfl <;> exact .inl rfl
  refine ⟨⟨_,same.1,_,Group.incl_refl _,same.2⟩,⟨?_,r,Group.incl_refl _,?_⟩,?_⟩
  · unfold A; rw [resource_upper_atom]
    apply upper_atom.mpr; rintro _ rfl
    exact ⟨_,_,sep,rfl,.inr rfl,.inr rfl⟩
  · unfold B; rw [resource_upper_atom]
    apply upper_atom.mpr; rintro _ rfl
    exact ⟨_,_,sep.symm,Heap.join_comm sep,.inr rfl,.inl rfl⟩
  · unfold A; rw [resource_bounds]
    rintro ⟨_,_,l,s,Z,d,a,b⟩
    obtain ⟨x,hx⟩ := s.live
    obtain ⟨f,m⟩ := (d.part x).mp hx
    have eq : x.2.join f = (Heap.cell p v).join (Heap.cell q v) :=
      congrArg Prod.snd (show attach x f = (v,(Heap.cell p v).join (Heap.cell q v))
        from l ((d.whole _).mpr ⟨x,f,m,rfl⟩))
    have empty : x.2 = Heap.emp := by
      rcases (show x.2 = Heap.emp ∨ x.2 = Heap.cell p v from upper_atom.mp a hx) with h|h
      · exact h
      rcases (show x.2 = Heap.emp ∨ x.2 = Heap.cell q v from upper_atom.mp b hx) with k|k
      · exact k
      have e := congrArg (fun g : Heap Loc => g.get p) (h.symm.trans k)
      rw [Heap.get_cell,miss ne] at e
      contradiction
    rw [empty,Heap.emp_join] at eq
    rcases (show f = Heap.cell p v ∨ f = Heap.cell q v from (d.legal m).2) with hp|hq
    · rw [hp,Heap.join_comm sep] at eq
      have e := congrArg (fun g : Heap Loc => g.get q) eq
      rw [miss ne.symm,Heap.join_owned (Heap.get_cell q v)] at e
      contradiction
    · rw [hq] at eq
      have e := congrArg (fun g : Heap Loc => g.get p) eq
      rw [miss ne,Heap.join_owned (Heap.get_cell p v)] at e
      contradiction

end
end CSL.Counterexample
