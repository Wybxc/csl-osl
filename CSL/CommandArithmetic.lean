import CSL.CommandRead
import CSL.CommandSource
import CSL.CommandCells

/-! One store per expression. Scratch values are neither part of a
contract nor stored in the heap. Source proofs quantify the ports once. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {I : Type}

private theorem deref {e : Expr Loc} {h : Heap Loc} {p v : Value Loc}
    (a : e h = some p) (b : load (val p) h = some v) : load e h = some v := by
  simpa only [load,a,val] using b

/-- One owned cell supplies both reads. The destination can be that
same cell, with the entire calculation preceding the write. -/
theorem double_in_place (p : Value Loc) (i : Int) :
    Triple (Atom (pt p (.int i))) [cmd| *p := *p + *p]
      (Atom (pt p (.int (i+i)))) := by
  have t := assign emp p (.int i) (.int (i+i)) (e := [operand| *p + *p]) (by
    intro h g; simp [arith,load_cell g])
  simpa only [hsep_emp] using t

theorem double_source :
    Source (fun ι : Fin 1 → Loc => let p := Value.loc (ι 0); [cmd| *p := *p + *p]) :=
  .store (.port 0) (.arith _ (.load (.port 0)) (.load (.port 0)))

/-- The destination and both operands follow the same pointer.
Only p is an entry point. Its contents q are a logical parameter. -/
theorem indirect_double (p q : Value Loc) (i : Int) :
    Triple (Atom (hsep (pt p q) (pt q (.int i)))) [cmd| **p := **p + **p]
      (Atom (hsep (pt p q) (pt q (.int (i+i))))) := by
  rw [hsep_comm,hsep_comm (pt p q) (pt q (.int (i+i)))]
  have t := assign (pt p q) q (.int i) (.int (i+i)) (e := [operand| **p + **p]) (by
    intro h m
    have v := load_cell m
    rw [hsep_comm] at m
    simp [arith,deref (load_cell m) v])
  apply t.congr
  intro s a h m
  have k := (a h).mp m
  rw [hsep_comm] at k
  funext a z
  simp only [store,slot,load_cell k,val]

theorem indirect_source :
    Source (fun ι : Fin 1 → Loc => let p := Value.loc (ι 0); [cmd| **p := **p + **p]) :=
  .store (.load (.port 0)) (.arith _ (.load (.load (.port 0))) (.load (.load (.port 0))))

private theorem inputs {p q r z x y : Value Loc} {h : Heap Loc}
    (m : cells r p q z x y h) :
    load (val p) h = some x ∧ load (val q) h = some y := by
  unfold cells at m
  rw [hsep_swap] at m
  refine ⟨load_cell m,?_⟩
  rw [← hsep_assoc,hsep_comm] at m
  exact load_cell m

/-- The relation between x and y is unrestricted. They can be different
functions of the same index. No cross product of their ranges is used. -/
theorem difference_squares (p q r z : Value Loc) (x y : I → Int) :
    Triple (Atom (fun h => ∃ i, cells r p q z (.int (x i)) (.int (y i)) h))
      [cmd| *r := (*p + *q) * (*p - *q)]
      (Atom (fun h => ∃ i, cells r p q (.int ((x i + y i) * (x i - y i)))
        (.int (x i)) (.int (y i)) h)) := by
  apply assign_indexed (fun _ => r) (fun _ => z)
    (fun i => .int ((x i + y i) * (x i - y i)))
    (fun i => hsep (pt p (.int (x i))) (pt q (.int (y i))))
  intro i h m
  obtain ⟨l,g⟩ := inputs m
  exact ⟨rfl,by simp [sub,arith,l,g]⟩

theorem arithmetic_source :
    Source (fun ι : Fin 3 → Loc =>
      let p := Value.loc (ι 0)
      let q := Value.loc (ι 1)
      let r := Value.loc (ι 2)
      [cmd| *r := (*p + *q) * (*p - *q)]) :=
  .store (.port 2) (.arith _ (.arith _ (.load (.port 0)) (.load (.port 1)))
    (.arith _ (.load (.port 0)) (.load (.port 1))))

/-- When *p = q, the two paths to the integer require one copy of q. -/
theorem aliased_sum (p q r z : Value Loc) (j : Int) :
    Triple (Atom (cells r p q z q (.int j))) [cmd| *r := **p + *q]
      (Atom (cells r p q (.int (j+j)) q (.int j))) := by
  apply assign
  intro h m
  obtain ⟨l,g⟩ := inputs m
  simp [arith,g,deref l g]

theorem indirect_sum_source :
    Source (fun ι : Fin 3 → Loc =>
      let p := Value.loc (ι 0)
      let q := Value.loc (ι 1)
      let r := Value.loc (ι 2)
      [cmd| *r := **p + *q]) :=
  .store (.port 2) (.arith _ (.load (.load (.port 0))) (.load (.port 1)))

/-- An additional pointee is needed only when the two access paths
lead to different cells. -/
theorem indirect_sum (p q r s z : Value Loc) (i j : Int) :
    Triple (Atom (hsep (pt r z) (cells p s q s (.int i) (.int j))))
      [cmd| *r := **p + *q]
      (Atom (hsep (pt r (.int (i+j))) (cells p s q s (.int i) (.int j)))) := by
  apply assign
  intro h m
  unfold cells at m
  rw [hsep_comm, hsep_assoc] at m
  have l := load_cell m
  rw [hsep_assoc (pt s _) (pt q _),hsep_swap (pt p _) (pt s _)] at m
  have a := load_cell m
  rw [← hsep_assoc, hsep_swap] at m
  simp [arith,deref l a,load_cell m]

/-- A missing pointer is encoded by unit. The extra load would fault
in that case, but is never selected. Both possibilities occur. -/
theorem optional_read (p q : Value Loc) (v : Value Loc) :
    Triple (Plus (Atom (pt p .unit)) (Atom (hsep (pt p q) (pt q v))))
      [cmd| *p := (if: *p == #() then 0 else **p)]
      (Plus (Atom (pt p (.int 0))) (Atom (hsep (pt p v) (pt q v)))) := by
  let e := [operand| if: *p == #() then 0 else **p]
  have missing := assign emp p .unit (.int 0) (e := e) (by
    intro h m; simp [e,select,equal,load_cell m,val])
  rw [hsep_emp,hsep_emp] at missing
  have present := assign (pt q v) p q v (e := e) (by
    intro h m
    have l := load_cell m
    rw [hsep_comm] at m
    have a := load_cell m
    have ne : q ≠ .unit := by
      obtain ⟨_,_,_,_,⟨t,rfl,_⟩,_⟩ := m
      simp
    simp [e,select,equal,l,deref l a,val,ne])
  exact missing.plus present

theorem optional_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| *p := (if: *p == #() then 0 else **p)]) :=
  .store (.port 0) (.select (.equal (.load (.port 0)) (.lit .unit))
    (.lit (.int 0)) (.load (.load (.port 0))))

/-- The corresponding command-level if is the same command, even at
a group where one arm has no input. -/
theorem optional_branch (p : Value Loc) :
    [cmd| if: *p == #() then *p := 0 else *p := **p] =
    [cmd| *p := (if: *p == #() then 0 else **p)] :=
  (store_select ..).symm

/-- Both loads always succeed together. There is no single integer
which can serve as their value on the two initial alternatives. -/
theorem double_two (p : Value Loc) :
    Triple (Plus (Atom (pt p (.int 1))) (Atom (pt p (.int 3))))
      [cmd| *p := *p + *p]
      (Plus (Atom (pt p (.int 2))) (Atom (pt p (.int 6)))) :=
  (double_in_place p 1).plus (double_in_place p 3)

/-- The input pointer need not be the same on every heap. The same
one-port command follows each heap's own pointer. -/
theorem indirect_family (p : Value Loc) (q : I → Value Loc) (x : I → Int) :
    Triple (Atom (fun h => ∃ i, hsep (pt (q i) (.int (x i))) (pt p (q i)) h))
      [cmd| **p := **p + **p]
      (Atom (fun h => ∃ i, hsep (pt (q i) (.int (x i + x i))) (pt p (q i)) h)) := by
  apply assign_indexed q (fun i => .int (x i)) (fun i => .int (x i + x i))
    (fun i => pt p (q i))
  intro i h m
  have a := load_cell m
  rw [hsep_comm] at m
  have r := load_cell m
  exact ⟨r,by simp [arith,deref r a]⟩

/-- Pairing marginal ranges would allow 1 + 3. Real evaluation never
mixes the heap holding 1 with the heap holding 3. -/
theorem double_not_four (i : Loc) :
    let p := Value.loc i
    ¬ Triple (Plus (Atom (pt p (.int 1))) (Atom (pt p (.int 3))))
       [cmd| *p := *p + *p] (Lower (Atom (pt p (.int 4)))) := by
  intro p t
  let r := (Group.one (Heap.cell i (.int 1))).union (Group.one (Heap.cell i (.int 3)))
  obtain ⟨s,_,q,v,d,u⟩ := ((double_two p).both t).run (spread_sees r)
    (plus_iff.mpr ⟨_,_,rfl,by rw [pt_loc,atom_one],by rw [pt_loc,atom_one]⟩)
  obtain ⟨l,k,rfl,b,g⟩ := plus_iff.mp q
  simp only [p,pt_loc,atom_one] at b g u
  subst l k v
  have h := d (x := Heap.cell i (.int 4)) rfl
  rcases h with e|e <;> simpa using congrArg (fun f => f.get i) e

theorem address_add_fault (p b : Loc) (a : Allocator Loc) (z) :
    let x := Value.loc p
    [cmd| *x := *x + 0] (Heap.cell p (.loc b)) a z ↔ z = none := by
  intro x; simp [x,store,arith,load,val]

theorem bad_destination (p : Loc) (a : Allocator Loc) (z) :
    let x := Value.loc p
    [cmd| **x := 1] (Heap.cell p .unit) a z ↔ z = none := by
  intro x; simp [x,store,slot,load,val]

end
end CSL.Cmd
