import CSL.CommandRounds
import CSL.CommandClients
import CSL.CommandReplacement

/-! A finite source program realizes the natural-number store choice.
A negative value records a pending delay. Finishing stores the number
of retry steps so far. No allocator or extra scratch slot is needed. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] (p : Value Loc)

def delay (p : Value Loc) : Cmd Loc := [cmd|
  *p := #(Value.int (-1)) ;;
  while: *p < 0 do choose((*p := 0 - *p - 1), (*p := *p - 1))]

theorem delay_source :
    Source (fun ι : Fin 1 → Loc => delay (.loc (ι 0))) := by
  unfold delay
  cmd_source

theorem delay_spec :
    Triple (Upper (Atom (fun h => ∃ v, pt p v h))) (delay p)
      (Atom (fun h => ∃ n : Nat, pt p (.int n) h)) := by
  let P (n : Nat) := Atom (pt p (.int (-(n : Int) - 1)))
  let Q (n : Nat) := Atom (pt p (.int n))
  have waiting (n) : P n ⊢ᶜ Upper (Atom (fun h => [operand| *p < 0] h = some (.bool true))) := by
    intro s m
    apply upper_atom.mpr
    intro h x
    simp [less,val,load_one ((m h).mp x)]
    <;> omega
  have done (n) : Q n ⊢ᶜ Upper (Atom (fun h => [operand| *p < 0] h = some (.bool false))) := by
    intro s m
    apply upper_atom.mpr
    intro h x
    simp [less,val,load_one ((m h).mp x)]
  have step (n : Nat) : Triple (P n)
      [cmd| choose((*p := 0 - *p - 1), (*p := *p - 1))] (Plus (Q n) (P (n+1))) := by
    have finish := assign emp p (.int (-(n : Int) - 1)) (.int n)
      (e := [operand| 0 - *p - 1]) (by
        intro h m
        simp [sub,arith,val,load_cell m]
        <;> omega)
    have retry := assign emp p (.int (-(n : Int) - 1)) (.int (-((n : Int)+1) - 1))
      (e := [operand| *p - 1]) (by
        intro h m
        simp [sub,arith,val,load_cell m]
        <;> omega)
    simpa only [P,Q,hsep_emp,Int.natCast_add,Int.natCast_one] using finish.either retry
  have full := loop_rounds P Q waiting done step
  exact (overwrite p (.int (-1))).bind
    (full.weaken (fun r m => ((sumOf_atom _ r).mp m).2))

/-- Equality on arbitrary heaps and at each original policy, including
a missing slot or a non-address. It only concerns this store family. -/
theorem delay_eq :
    delay p = choice (fun i : Nat => store (val p) (val (.int i))) := by
  funext h a
  by_cases own : hsep (fun x => ∃ v, pt p v x) (fun _ => True) h
  · have prog : Program (delay p) := by
      unfold delay
      exact .seq (.store (.val _) (.val _)) (.loop (.less (.load (.val _)) (.val _))
        ((Program.store (.val _) (.sub (.sub (.val _) (.load (.val _))) (.val _))).either
          (.store (.val _) (.sub (.load (.val _)) (.val _)))))
    exact agree_local prog (.choice (fun _ => .store (.val _) (.val _)))
      (delay_spec p) (delays p) own a a
  have bad : slot (val p) h = none := by
    cases p with
    | loc q =>
      cases v : h.get q with
      | none => simp [slot,val,v]
      | some w =>
        have m : hsep (pt (.loc q) w) (fun _ => True) h :=
          (cell_split q).mpr ⟨h.put q none,Heap.get_put ..,trivial,
            by rw [Heap.put_put,Heap.put_same v]⟩
        obtain ⟨x,f,d,u,b,l⟩ := m
        exact (own ⟨x,f,d,u,⟨w,b⟩,l⟩).elim
    | _ => rfl
  have fault (v : Value Loc) (z) : store (val p) (val v) h a z ↔ z = none := by
    simp only [store,bad]
    rfl
  funext z
  apply propext
  simp [delay,seq,extend_apply,Outcome.bind_mem,fault,choice]

end
end CSL.Cmd
