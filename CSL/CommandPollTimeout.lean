import CSL.CommandPollPayment

/-! An unanswered timeout is a valid refusal for the payment client.
The answer cell must still exist because cleanup will free it. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] (q d : Value Loc) (start stop : Nat)

/-- Either receive approval at start, or time out at stop while
the request is still pending. The caller sets its own cutoff. -/
def timeout (q d : Value Loc) (start stop : Nat) : Cmd Loc :=
  [cmd| choose((*d := #(Value.int start) ;; *q := #true),(*d := #(Value.int stop)))]

theorem timeout_source :
    Source (fun ι : Fin 2 → Loc => timeout (.loc (ι 0)) (.loc (ι 1)) start stop) := by
  unfold timeout
  cmd_source

theorem timeout_spec :
    Triple (Atom (record q d 0 .unit)) (timeout q d start stop)
      (Plus (Atom (record q d start (.bool true))) (Atom (record q d stop .unit))) := by
  have write (i : Nat) : Triple (Atom (record q d 0 .unit)) [cmd| *d := #(Value.int i)]
      (Atom (record q d i .unit)) := by
    unfold record
    rw [hsep_comm,hsep_comm (pt q _) (pt d (.int i))]
    exact assign _ d (.int 0) (.int i) (e := val _) (fun _ _ => rfl)
  exact (write start).bind (assign _ q .unit (.bool true) (e := val _) (fun _ _ => rfl))
    |>.either (write stop)

theorem timeout_selected (L : Nat) (early : start < L) (late : L ≤ stop) :
    Triple (Atom (record q d 0 .unit)) (timeout q d start stop)
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) := by
  apply (timeout_spec q d start stop).weaken
  intro s m
  obtain ⟨u,w,rfl,y,n⟩ := plus_iff.mp m
  refine plus_iff.mpr ⟨u,w,rfl,upper_atom.mpr ?_,upper_atom.mpr ?_⟩
  · intro h t
    exact due_selected q d L true h ⟨start,true,by simp [early],(y h).mp t⟩
  · intro h t
    exact (selected_cells _ _ _ _ _).mpr ⟨stop,.unit,(n h).mp t,
      by simp [Nat.not_lt.mpr late]⟩

private theorem initial {p t : Loc} (ne : p ≠ t) :
    ∃ h, record (.loc p) (.loc t) 0 .unit h :=
  ⟨_,cell_intro (h := Heap.cell t (.int 0)) (Heap.get_other _ _ ne) (by simp)⟩

/-- Outside the interval the client either lacks an approval or
tries to branch on unit. Distinct ports rule out a vacuous precondition. -/
theorem timeout_iff {p t : Loc} (ne : p ≠ t) (L : Nat) :
    let q := Value.loc p
    let d := Value.loc t
    Triple (Atom (record q d 0 .unit)) (timeout q d start stop)
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) ↔
    start < L ∧ L ≤ stop := by
  intro q d
  refine ⟨fun z => ?_,fun e => timeout_selected _ _ _ _ _ e.1 e.2⟩
  obtain ⟨s,_,u,v⟩ := ((timeout_spec q d start stop).both z).run
    (spread_sees ⟨_,initial ne⟩) (fun _ => Iff.rfl)
  obtain ⟨x,y,rfl,ok,pending⟩ := plus_iff.mp u
  obtain ⟨cover,hit,_⟩ := plus_upper_iff.mp v
  have test {i : Nat} {w : Value Loc} {h} (m : record q d i w h) {b}
      (t : selected q d L b h) : (if i < L then w else Value.bool false) = .bool b := by
    have flag := load_cell m
    rw [record,hsep_comm] at m
    by_cases e : i < L <;> simpa [select,less,val,load_cell m,flag,e] using t.2
  constructor
  · obtain ⟨h,k,m⟩ := lower_upper_atom.mp hit
    rcases k with i|i
    · have e := test ((ok h).mp i) m
      by_cases t : start < L
      · exact t
      · simp [t] at e
    · have e := test ((pending h).mp i) m
      split at e <;> cases e
  · obtain ⟨h,i⟩ := y.live
    have e := upper_atom.mp cover (show (x.union y).has h from .inr i)
    have m := (pending h).mp i
    apply Nat.le_of_not_lt
    intro t
    rcases e with e|e <;> have u := test m e <;> simp [t] at u

theorem timeout_not_format {p t : Loc} (ne : p ≠ t) :
    ¬ Triple (Atom (record (.loc p) (.loc t) 0 .unit)) (timeout (.loc p) (.loc t) start stop)
      (Upper (Atom (replies (.loc p) (.loc t) (fun _ _ => True)))) := by
  intro z
  obtain ⟨s,_,u,v⟩ := ((timeout_spec _ _ start stop).both z).run
    (spread_sees ⟨_,initial ne⟩) (fun _ => Iff.rfl)
  obtain ⟨x,y,rfl,_,j⟩ := plus_iff.mp u
  obtain ⟨h,i⟩ := y.live
  obtain ⟨_,b,_,w⟩ := upper_atom.mp v (show (x.union y).has h from .inr i)
  have e := (load_cell ((j h).mp i)).symm.trans (load_cell w)
  cases e

end
end CSL.Cmd.Poll
