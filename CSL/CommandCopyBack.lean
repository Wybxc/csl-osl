import CSL.CommandRelocate

/-! Returning a result through the original cell, without a binder.
The finite Boolean code branches before disposal. An arbitrary
literal table exploits the unbounded Choice of the source language.
A second owned cell works for every value, including records with pointers. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc J : Type} [InfiniteLoc Loc] {p b r : Loc}
  {g : Heap Loc} {w : Value Loc}

private theorem finish_value (ne : b ≠ p) (freeB : g.get b = none) (old : g.get p = some w)
    (a : Allocator Loc) (z) :
    let x := Value.loc p
    [cmd| free(*x) ;; *x := w] ((g.put b (some w)).put p (some (.loc b))) a z ↔
      z = some g := by
  intro x
  rw [seq_single _ (free_temp ne freeB a)]
  simp [store,val,x,slot,Heap.put_same old]

private theorem indirect_read (ne : b ≠ p) :
    let x := Value.loc p
    [operand| **x] ((g.put b (some w)).put p (some (.loc b))) = some w := by
  intro x
  simp [load,val,x,Heap.get_other _ _ ne]

def copyFlag (x : Value Loc) : Cmd Loc :=
  [cmd| if: **x then (free(*x) ;; *x := #true)
        else (free(*x) ;; *x := #false)]

theorem copyFlag_source :
    Source (fun ι : Fin 1 → Loc => copyFlag (.loc (ι 0))) := by
  unfold copyFlag
  cmd_source

theorem copyFlag_eval {v : Bool} (ne : b ≠ p) (freeB : g.get b = none)
    (old : g.get p = some (.bool v)) (a : Allocator Loc) (z) :
    copyFlag (.loc p) ((g.put b (g.get p)).put p (some (.loc b))) a z ↔ z = some g := by
  rw [old,copyFlag,branch,indirect_read ne]
  cases v <;> exact finish_value ne freeB old a z

/-- The branch parameter is a literal fixed by the source. Incorrect
guesses have no outcome. The table need not be finite. -/
def copyBy [Nonempty J] (table : J → Value Loc) (x : Value Loc) : Cmd Loc :=
  choice fun j => [cmd| if: **x == #(table j) then (free(*x) ;; *x := #(table j))
                         else {diverge}]

theorem copyBy_source [Nonempty J] (table : J → Value Loc) (data : ∀ j, Literal (table j)) :
    Source (fun ι : Fin 1 → Loc => copyBy table (.loc (ι 0))) := by
  refine .choice (cs := fun j ι =>
    let x := Value.loc (ι 0)
    [cmd| if: **x == #(table j) then (free(*x) ;; *x := #(table j)) else {diverge}]) ?_
  intro j
  exact .branch (.equal (.load (.load (.port 0))) (.lit (data j)))
    (.seq (.free (.load (.port 0))) (.store (.port 0) (.lit (data j)))) .diverge

theorem copyBy_eval [Nonempty J] (table : J → Value Loc)
    (ne : b ≠ p) (freeB : g.get b = none) (old : ∃ j, g.get p = some (table j))
    (a : Allocator Loc) (z) :
    copyBy table (.loc p) ((g.put b (g.get p)).put p (some (.loc b))) a z ↔ z = some g := by
  obtain ⟨i,old⟩ := old
  rw [old]
  unfold copyBy choice
  simp only [branch,equal,indirect_read ne,val,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  constructor
  · rintro ⟨j,u⟩
    by_cases eq : table i = table j
    · rw [← eq,decide_eq_true rfl] at u
      exact (finish_value ne freeB old a z).mp u
    · rw [decide_eq_false eq] at u
      contradiction
  · intro e
    refine ⟨i,?_⟩
    rw [decide_eq_true rfl]
    exact (finish_value ne freeB old a z).mpr e


/-- The scratch cell is already owned. Its previous unit contents
are restored. The payload w can even carry concealed pointers. -/
def copyVia (x y : Value Loc) : Cmd Loc :=
  [cmd| *y := **x ;; free(*x) ;; *x := *y ;; *y := #()]

theorem copyVia_source :
    Source (fun ι : Fin 2 → Loc => copyVia (.loc (ι 0)) (.loc (ι 1))) := by
  unfold copyVia
  cmd_source

private theorem commute (ne : r ≠ p) (h : Heap Loc) (u v : Option (Value Loc)) :
    (h.put p u).put r v = (h.put r v).put p u := by
  ext i
  by_cases e : i = r
  · subst i; rw [Heap.get_put,Heap.get_other _ _ ne,Heap.get_put]
  rw [Heap.get_other _ _ e]
  by_cases d : i = p
  · subst i; simp
  rw [Heap.get_other _ _ d,Heap.get_other _ _ d,Heap.get_other _ _ e]

theorem copyVia_eval (rp : r ≠ p) (room : g.get r = some .unit) (ne : b ≠ p)
    (freeB : g.get b = none) (old : g.get p = some w) (a : Allocator Loc) (z) :
    copyVia (.loc p) (.loc r) ((g.put b (g.get p)).put p (some (.loc b))) a z ↔
      z = some g := by
  have rb : r ≠ b := by rintro rfl; cases freeB.symm.trans room
  let h := g.put r (some w)
  let x := Value.loc p
  let y := Value.loc r
  have read : ((g.put b (some w)).put p (some (.loc b))).get r = some .unit := by
    rwa [Heap.get_other _ _ rp,Heap.get_other _ _ rb]
  have first (o) : [cmd| *y := **x] ((g.put b (some w)).put p (some (.loc b))) a o ↔
      o = some ((h.put b (some w)).put p (some (.loc b))) := by
    simp only [store,x,y,slot_val r read,indirect_read ne,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,commute rp,commute rb,h]
  have missing : h.get b = none := (Heap.get_other _ _ rb.symm).trans freeB
  have third (o) : [cmd| *x := *y] (h.put p (some (.loc b))) a o ↔ o = some h := by
    have value : h.get p = some w := (Heap.get_other _ _ rp.symm).trans old
    simp [store,slot,x,y,val,load,Heap.get_other _ _ rp,Heap.put_same value,h]
  rw [old,copyVia,seq_single _ first,seq_single _ (free_temp ne missing a),seq_single _ third]
  simp [store,val,slot,h,Heap.put_same room]


/-- With an owned unit cell at a different entry, even an arbitrary
payload can pass through the temporary. This is exact per policy. -/
theorem copyVia_roundtrip (rp : r ≠ p) (room : g.get r = some .unit)
    (old : g.get p = some w) (a : Allocator Loc) (z) :
    let x := Value.loc p
    [cmd| *x := alloc(*x) ;; {copyVia x (.loc r)}] g a z ↔ z = some g := by
  intro x
  have step b (u : a.offers g b) :
      copyVia x (.loc r) ((g.put b (some w)).put p (some (.loc b))) a z ↔
        z = some g := by
    have ne : b ≠ p := by rintro rfl; cases old.symm.trans (a.clear u)
    simpa only [old] using copyVia_eval rp room ne (a.clear u) old a z
  rw [seq,extend_apply,Outcome.bind_mem]
  simp only [alloc,show load (val x) g = some w from old,show slot (val x) g = some p from slot_val p old]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨b,u,t⟩,v⟩)
    · contradiction
    cases Option.some.inj t
    exact (step b u).mp v
  · intro eq
    obtain ⟨b,u⟩ := a.ready g
    exact .inr ⟨_,⟨b,u,rfl⟩,(step b u).mpr eq⟩

end
end CSL.Cmd
