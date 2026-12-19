import CSL.CommandControl
import CSL.CommandSyntax
import CSL.CommandRelease

/-! Copying a guard into a numeric flag, unbounded input countdowns
and a group whose true branch never returns. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- A read-only guard, evaluated while both cells are still present. -/
theorem mark (p q u : Value Loc) :
    let state := fun b w => Atom (hsep (pt p (.bool b)) (pt q w))
    Triple (Plus (state true u) (state false u))
      [cmd| if: *p then *q := 1 else *q := 0]
      (Plus (state true (.int 1)) (state false (.int 0))) := by
  intro state
  have write (b : Bool) (n : Int) :
      Triple (state b u) [cmd| *q := #(Value.int n)] (state b (.int n)) := by
    have t := assign (pt p (.bool b)) q u (.int n) (e := val (.int n)) (by intros; rfl)
    rw [hsep_comm,hsep_comm (pt q (.int n))] at t
    exact t
  have test (b : Bool) : state b u ⊢ᶜ Upper (Atom (fun h => load (val p) h = some (.bool b))) :=
    fun _ g => upper_atom.mpr (fun h i => load_cell ((g h).mp i))
  exact (branch_yes (test true) (write true 1)).plus (branch_no (test false) (write false 0))

private theorem load_one {p w : Value Loc} {h : Heap Loc} (m : pt p w h) :
    load (val p) h = some w :=
  load_cell (F := emp) (by rwa [hsep_emp])

/-- Each iteration sees the updated counter. The final test is read-only. -/
theorem countdown (p : Value Loc) (n : Nat) :
    Triple (Atom (pt p (.int n))) [cmd| while: 0 < *p do *p := (*p - 1)]
      (Atom (pt p (.int 0))) := by
  induction n with
  | zero =>
    apply loop_done
    intro s m
    apply upper_atom.mpr
    intro h u
    simp [less,val,load_one ((m h).mp u)]
  | succ n ih =>
    have body : Triple (Atom (pt p (.int (n+1)))) [cmd| *p := (*p - 1)]
        (Atom (pt p (.int n))) := by
      have a := assign emp p (.int (n+1)) (.int n) (e := [operand| *p - 1]) (by
        intro h m; simp [sub,arith,val,load_cell m])
      simpa only [hsep_emp] using a
    refine loop_more ?_ body ih
    intro s m
    apply upper_atom.mpr
    intro h u
    simp [less,val,load_one ((m h).mp u)]

theorem countdown_program (p : Value Loc) :
    Program [cmd| while: 0 < *p do *p := (*p - 1)] :=
  .loop (.less (.val _) (.load (.val _)))
    (.store (.val _) (.sub (.load (.val _)) (.val _)))

/-- The only normal exit comes from the false inputs. -/
theorem wait_mixed (p : Value Loc) :
    Triple (Plus (Atom (pt p (.bool true))) (Atom (pt p (.bool false))))
      [cmd| while: *p do skip] (Atom (pt p (.bool false))) := by
  have test (b : Bool) : Atom (pt p (.bool b)) ⊢ᶜ
      Upper (Atom (fun h => load (val p) h = some (.bool b))) :=
    fun _ m => upper_atom.mpr (fun h u => load_one ((m h).mp u))
  exact loop_invariant_sum (test true) (skip_spec _) (loop_done (test false) _)

/-- The same loop cannot have an ordinary triple on the true input alone. -/
theorem wait_alone (p : Loc) (Q : HCtx Loc) :
    let x := Value.loc p
    ¬ Triple (Atom (pt x (.bool true))) [cmd| while: *x do skip] Q := by
  intro x t
  let h := Heap.cell p (.bool true)
  obtain ⟨g,l⟩ := t.progress .allFree (x := h) (by rw [pt_loc,atom_one])
  have test : Atom (pt x (.bool true)) ⊢ᶜ
      Upper (Atom (fun g => load (val x) g = some (.bool true))) :=
    fun _ m => upper_atom.mpr (fun g u => load_one ((m g).mp u))
  exact loop_no_exit test (skip_spec _) (fixed_sees .allFree (Group.one h))
    (by rw [pt_loc,atom_one]) (a := .allFree) (h := h) ⟨rfl,h,rfl,rfl⟩ (some g) l

/-- The positive runs need no common fuel bound. Every nonempty
collection of natural counters ends at exactly the zero cell. -/
theorem countdown_any (p : Value Loc) :
    Triple (Upper (Atom (fun h => ∃ n : Nat, pt p (.int n) h)))
      [cmd| while: 0 < *p do *p := (*p - 1)] (Atom (pt p (.int 0))) := by
  apply Triple.weaken (Q := Upper (Atom (pt p (.int 0))))
  · apply each
    rintro _ ⟨n,i,rfl,rfl⟩ a
    obtain ⟨s,u,v⟩ := (countdown (.loc i) n).test a (Heap.cell i (.int n))
      (by rw [pt_loc,atom_one])
    obtain ⟨g,t⟩ := s.live
    exact ⟨u.safe,⟨g,(u.mem g).mpr t⟩,fun y b => (v y).mp ((u.mem y).mp b)⟩
  · intro s m
    obtain ⟨g,u⟩ := s.live
    obtain ⟨i,rfl,rfl⟩ := upper_atom.mp m u
    intro h
    refine ⟨fun t => upper_atom.mp m t,?_⟩
    rw [pt_loc]
    rintro rfl
    exact u

theorem countdown_framed (p : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Upper (Atom (fun h => ∃ n : Nat, pt p (.int n) h))) R)
      [cmd| while: 0 < *p do *p := (*p - 1)]
      (Sep (Atom (pt p (.int 0))) R) :=
  independent (countdown_any p) (countdown_program p) (tight_atom _) R

/-- An invalid guard is a fault even if the body would do nothing. -/
theorem loop_invalid {e : Expr Loc} {h : Heap Loc}
    (invalid : ∀ b, e h ≠ some (.bool b)) (c : Cmd Loc) (a : Allocator Loc) (z) :
    loop e c h a z ↔ z = none := by
  rw [loop_unfold]
  exact branch_fault invalid _ _ _ _

theorem choice_fault (p : Loc) (a : Allocator Loc) (z) :
    let x := Value.loc p
    let h := Heap.cell p (.int 0)
    [cmd| choose(skip, (while: *x do skip))] h a z ↔ z = some h ∨ z = none := by
  intro x h
  have bad : ∀ b, load (val x) h ≠ some (.bool b) := by
    intro b; simp [x,h,load,val]
  rw [either_eval,loop_invalid bad]
  rfl

/-- On the true input the body succeeds, but the next guard must
read a cell which has since been freed. -/
theorem freed_guard (p : Loc) (a : Allocator Loc) (z) :
    let x := Value.loc p
    [cmd| while: *x do free(x)] (Heap.cell p (.bool true)) a z ↔ z = none := by
  intro x
  let h := Heap.cell p (.bool true)
  have one (v) : free (val x) h a v ↔ v = some Heap.emp := by
    simp only [x,h,free,slot_val p (Heap.get_cell p (.bool true))]
    simp [Heap.cell,Heap.put_same (Heap.get_emp p)]
  have yes : load (val x) h = some (.bool true) := Heap.get_cell ..
  rw [loop_unfold,branch,yes]
  exact (seq_single _ one _).trans
    (loop_invalid (e := load (val x)) (fun b => by simp [x,load,val]) _ _ _)

/-- The false input still exits normally, but it cannot mask the fault. -/
theorem mixed_guard_fails (p : Loc) (Q : HCtx Loc) :
    let x := Value.loc p
    ¬ Triple (Plus (Atom (pt x (.bool true))) (Atom (pt x (.bool false))))
      [cmd| while: *x do free(x)] Q := by
  intro x t
  let u := Heap.cell p (.bool true)
  let v := Heap.cell p (.bool false)
  let r := (Group.one u).union (Group.one v)
  obtain ⟨_,m,_⟩ := t.run (fixed_sees .allFree r)
    (plus_iff.mpr ⟨_,_,rfl,by rw [pt_loc,atom_one],by rw [pt_loc,atom_one]⟩)
  exact step_safe m (a := .allFree) (x := u) ⟨rfl,u,.inl rfl,rfl⟩
    ((freed_guard p .allFree none).mpr rfl)

theorem mark_program (p q : Value Loc) :
    Program [cmd| if: *p then *q := 1 else *q := 0] :=
  .branch (.load (.val _)) (.store (.val _) (.val _)) (.store (.val _) (.val _))

theorem wait_program (p : Value Loc) :
    Program [cmd| while: *p do skip] :=
  .loop (.load (.val _)) .skip

theorem freed_guard_program (p : Value Loc) :
    Program [cmd| while: *p do free(p)] :=
  .loop (.load (.val _)) (.free (.val _))

theorem choice_fault_program (p : Value Loc) :
    Program [cmd| choose(skip, (while: *p do skip))] :=
  .either .skip (wait_program p)

end
end CSL.Cmd
