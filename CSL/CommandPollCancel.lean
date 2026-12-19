import CSL.CommandPollCases

/-! Reading the guard correctly does not certify the caller's cleanup.
The late path has already released the answer cell. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] (q d : Value Loc) (L : Nat)

def cancel (q d : Value Loc) (L : Nat) : Cmd Loc :=
  [cmd| choose((*q := #true),(*d := #(Value.int L) ;; free(q)))]

theorem cancel_source :
    Source (fun ι : Fin 2 → Loc => cancel (.loc (ι 0)) (.loc (ι 1)) L) := by
  unfold cancel
  cmd_source

theorem cancel_spec :
    Triple (Atom (record q d 0 .unit)) (cancel q d L)
      (Plus (Atom (record q d 0 (.bool true))) (Atom (pt d (.int L)))) := by
  apply Triple.either
  · exact assign _ q .unit (.bool true) (e := val _) (fun _ _ => rfl)
  · have set : Triple (Atom (record q d 0 .unit)) [cmd| *d := #(Value.int L)]
        (Atom (record q d L .unit)) := by
      unfold record
      rw [hsep_comm,hsep_comm (pt q _) (pt d (.int L))]
      exact assign _ d (.int 0) (.int L) (e := val _) (fun _ _ => rfl)
    apply set.bind
    exact ((dispose_upper q .unit (pt d (.int L))).strengthen
      (fun s m => ⟨s,Group.incl_refl _,m⟩)).weaken (upper_unique (pt_unique _ _))

theorem cancel_guards (positive : 0 < L) :
    let test := [operand| if: *d < #(Value.int L) then *q else #false]
    Triple (Atom (record q d 0 .unit)) (cancel q d L)
      (Plus (Upper (Atom (fun h => test h = some (.bool true))))
        (Upper (Atom (fun h => test h = some (.bool false))))) := by
  intro test
  apply (cancel_spec q d L).weaken
  intro s m
  obtain ⟨u,w,rfl,y,n⟩ := plus_iff.mp m
  refine plus_iff.mpr ⟨u,w,rfl,upper_atom.mpr ?_,upper_atom.mpr ?_⟩
  · intro h t
    exact (due_selected q d L true h ⟨0,true,by simp [positive],(y h).mp t⟩).2
  · intro h t
    simp [test,select,less,val,load_one ((n h).mp t)]

/-- The late branch reaches the double release under every policy.
The failure is independent of the implementation of credit. -/
theorem cancel_fault {p t a r : Loc} {v k : Int} {h : Heap Loc}
    (initial : ready (.loc p) (.loc t) (.loc a) (.loc r) v k h)
    (pay : Cmd Loc) (α : Allocator Loc) :
    collect (.loc p) (.loc t) (.loc a) L (cancel (.loc p) (.loc t) L) pay h α none := by
  rw [ready,hsep_comm,record,hsep_assoc] at initial
  have flag : h.get p = some .unit := load_cell initial
  rw [hsep_swap] at initial
  have count : h.get t = some (.int 0) := load_cell initial
  have ne : p ≠ t := by rintro rfl; cases flag.symm.trans count
  let g := h.put t (some (.int L))
  let u := g.put p none
  have present : g.get p = some .unit := (Heap.get_other _ _ ne).trans flag
  have late : u.get t = some (.int L) := (Heap.get_other _ _ ne.symm).trans (Heap.get_put ..)
  have missing : u.get p = none := Heap.get_put ..
  apply seq_fault.mpr
  refine .inr ⟨u,?_,?_⟩
  · rw [cancel,either_eval]
    exact .inr (seq_normal.mpr ⟨g,by simp [store,slot_val t count,val,g],
      by simp [free,slot_val p present,u]⟩)
  · have test :
        [operand| if: *#(Value.loc t) < #(Value.int L) then *#(Value.loc p) else #false] u =
        some (.bool false) := by simp [select,less,val,load,late]
    rw [finish,seq_fault,branch,test]
    cases held : u.get a with
    | none => exact .inl (by simp [free,slot,val,held])
    | some w =>
      have diff : p ≠ a := by rintro rfl; cases missing.symm.trans held
      have absent := (Heap.get_other u none diff).trans missing
      exact .inr ⟨u.put a none,by simp [free,slot_val a held],
        .inl ⟨rfl,by simp [free,slot,val,absent]⟩⟩

end
end CSL.Cmd.Poll
