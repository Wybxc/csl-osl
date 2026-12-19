import CSL.CommandRules
import CSL.CommandSyntax
import CSL.Primitives

/-! Two schedules of writes to three public cells. The intermediate
contract is a single assertion on all the reachable heaps. -/
namespace CSL.Cmd
open Classical
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] (p q r : Value Loc)

def cells (x y z : Value Loc) : HProp Loc :=
  hsep (pt p x) (hsep (pt q y) (pt r z))

theorem choose_first (x y z : Value Loc) :
    Triple (Atom (cells p q r x y z)) [cmd| choose(*p := 0, *p := 1)]
      (Plus (Atom (cells p q r (.int 0) y z)) (Atom (cells p q r (.int 1) y z))) :=
  (assign _ _ _ _ (by intros; rfl)).either (assign _ _ _ _ (by intros; rfl))

theorem copy_second (x y z : Value Loc) :
    Triple (Atom (cells p q r x y z)) [cmd| *q := *p] (Atom (cells p q r x x z)) := by
  unfold cells
  rw [hsep_swap (pt p x) (pt q y),hsep_swap (pt p x) (pt q x)]
  apply assign
  intro h m
  rw [hsep_swap] at m
  exact load_cell m

theorem compare_cells (x y z : Value Loc) :
    Triple (Atom (cells p q r x y z)) [cmd| *r := (*p == *q)]
      (Atom (cells p q r x y (.bool (decide (x = y))))) := by
  unfold cells
  rw [← hsep_assoc,← hsep_assoc,hsep_comm _ (pt r z),hsep_comm _ (pt r (.bool _))]
  apply assign
  intro h m
  rw [hsep_comm, hsep_assoc] at m
  have l := load_cell m
  rw [hsep_swap] at m
  simp [equal,l,load_cell m]

theorem diagonal (x y z : Value Loc) :
    Triple (Atom (cells p q r x y z)) [cmd| choose(*p := 0, *p := 1) ;; *q := *p]
      (Plus (Atom (cells p q r (.int 0) (.int 0) z))
        (Atom (cells p q r (.int 1) (.int 1) z))) :=
  (choose_first p q r x y z).bind
    ((copy_second p q r _ y z).plus (copy_second p q r _ y z))

theorem copied (x y z : Value Loc) :
    Triple (Atom (cells p q r x y z))
      [cmd| choose(*p := 0, *p := 1) ;; *q := *p ;; *r := (*p == *q)]
      (Plus (Atom (cells p q r (.int 0) (.int 0) (.bool true)))
        (Atom (cells p q r (.int 1) (.int 1) (.bool true)))) := by
  rw [← seq_assoc]
  have compare := (compare_cells p q r (.int 0) (.int 0) z).plus
    (compare_cells p q r (.int 1) (.int 1) z)
  simpa using (diagonal p q r x y z).bind compare

theorem copied_program :
    Program [cmd| choose(*p := 0, *p := 1) ;; *q := *p ;; *r := (*p == *q)] :=
  .seq (.either (.store (.val _) (.val _)) (.store (.val _) (.val _)))
    (.seq (.store (.val _) (.load (.val _)))
      (.store (.val _) (.equal (.load (.val _)) (.load (.val _)))))


/-- For three distinct locations every proposed initial contents
triple has an actual heap witnessing the precondition. -/
theorem cells_live {i j k : Loc} (a : i ≠ j) (b : i ≠ k) (d : j ≠ k)
    (x y z : Value Loc) : ∃ s, Atom (cells (.loc i) (.loc j) (.loc k) x y z) s := by
  let h := Heap.cell i x
  let f := Heap.cell j y
  let g := Heap.cell k z
  refine ⟨⟨_,h.join (f.join g),?_⟩,fun _ => Iff.rfl⟩
  exact ⟨h,_,(Heap.disj_join ..).mpr ⟨cell_disjoint a _ _,cell_disjoint b _ _⟩,
    rfl,⟨_,rfl,rfl⟩,f,g,cell_disjoint d _ _,rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩

end
end CSL.Cmd
