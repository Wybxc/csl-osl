import CSL.CommandPoll

/-! The answer bit and the recorded delay have to occur together.
Knowing the set of each coordinate separately loses this information. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q d : Value Loc} {L : Nat}
  {A : Nat → Bool → Prop} {s : Group (Heap Loc)}

def marginals (q d : Value Loc) : HCtx Loc :=
  Both (Upper (Atom (replies q d (fun _ _ => True)))) (Both
    (AllOf (fun i => Lower (Upper (Atom (fun h => ∃ b, record q d i (.bool b) h)))))
    (AllOf (fun b => Lower (Upper (Atom (fun h => ∃ i, record q d i (.bool b) h))))))

/-- The client credits a reply just when it is an approval strictly
before the cutoff. The boolean index is the effective decision. -/
def due (q d : Value Loc) (L : Nat) (x : Bool) : HProp Loc :=
  replies q d (fun i b => (if i < L then b else false) = x)

private theorem realize (m : Atom (replies q d A) s) (i : Nat) (b : Bool) (a : A i b) :
    ∃ g, s.has g ∧ record q d i (.bool b) g := by
  obtain ⟨h,t⟩ := s.live
  obtain ⟨_,_,_,_,_,sep,rfl,⟨p,rfl,rfl⟩,⟨r,rfl,rfl⟩⟩ := (m h).mp t
  have ne : p ≠ r := by rintro rfl; simpa using sep p
  have can : ∃ g, record (.loc p) (.loc r) i (.bool b) g := by
    refine ⟨_,cell_intro (h := Heap.cell r (.int i)) ?_ (by simp)⟩
    exact Heap.get_other _ _ ne
  obtain ⟨g,k⟩ := can
  exact ⟨g,(m g).mpr ⟨i,b,a,k⟩,k⟩

theorem marginals_of (times : ∀ i, ∃ b, A i b) (bits : ∀ b, ∃ i, A i b) :
    Atom (replies q d A) ⊢ᶜ marginals q d := by
  intro u m
  refine ⟨upper_atom.mpr ?_,?_,?_⟩
  · intro h t
    obtain ⟨i,b,_,v⟩ := (m h).mp t
    exact ⟨i,b,trivial,v⟩
  · intro i
    obtain ⟨b,a⟩ := times i
    obtain ⟨g,k,v⟩ := realize m i b a
    exact lower_upper_atom.mpr ⟨g,k,b,v⟩
  · intro b
    obtain ⟨i,a⟩ := bits b
    obtain ⟨g,k,v⟩ := realize m i b a
    exact lower_upper_atom.mpr ⟨g,k,i,v⟩

theorem both_marginals (q d : Value Loc) :
    Triple (Atom (record q d 0 .unit))
      (poll q d [cmd| choose((*q := #true),(*q := #false))]) (marginals q d) :=
  (both_spec q d).weaken (marginals_of (fun _ => ⟨true,trivial⟩) (fun _ => ⟨0,trivial⟩))

theorem late_marginals (q d : Value Loc) (positive : 0 < L) :
    Triple (Atom (record q d 0 .unit))
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true])
      (marginals q d) := by
  apply (late_spec q d L).weaken
  apply marginals_of (A := fun i b => b = decide (L ≤ i)) (fun _ => ⟨_,rfl⟩)
  intro b
  cases b
  · exact ⟨0,by simp [Nat.ne_of_gt positive]⟩
  · exact ⟨L,by simp⟩

/-- All delays already imply a missed deadline, including at zero.
Only timely approval needs an additional joint witness. -/
theorem joint_iff (m : marginals q d s) :
    Plus (Upper (Atom (due q d L true))) (Upper (Atom (due q d L false))) s ↔
    Lower (Upper (Atom (due q d L true))) s := by
  refine ⟨fun t => (plus_upper_iff.mp t).2.1,fun hit => ?_⟩
  apply plus_upper_iff.mpr
  refine ⟨upper_atom.mpr ?_,hit,?_⟩
  · intro h x
    obtain ⟨i,b,_,v⟩ := upper_atom.mp m.1 x
    cases e : if i < L then b else false with
    | false => exact .inr ⟨i,b,e,v⟩
    | true => exact .inl ⟨i,b,e,v⟩
  · obtain ⟨h,t,b,v⟩ := lower_upper_atom.mp (m.2.1 L)
    exact lower_upper_atom.mpr ⟨h,t,L,b,by simp,v⟩

theorem both_due (q d : Value Loc) (positive : 0 < L) :
    Triple (Atom (record q d 0 .unit))
      (poll q d [cmd| choose((*q := #true),(*q := #false))])
      (Plus (Upper (Atom (due q d L true))) (Upper (Atom (due q d L false)))) := by
  apply (both_spec q d).weaken
  intro u m
  have full := marginals_of (fun _ => ⟨true,trivial⟩) (fun _ => ⟨0,trivial⟩) m
  obtain ⟨g,t,v⟩ := realize m 0 true trivial
  exact (joint_iff full).mpr (lower_upper_atom.mpr ⟨g,t,0,true,by simp [positive],v⟩)

theorem late_only (q d : Value Loc) (L : Nat) :
    Triple (Atom (record q d 0 .unit))
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true])
      (Upper (Atom (due q d L false))) := by
  apply (late_spec q d L).weaken
  intro s m
  apply upper_atom.mpr
  intro h t
  obtain ⟨i,_,rfl,v⟩ := (m h).mp t
  refine ⟨i,_,?_,v⟩
  by_cases b : i < L <;> simp [b]

end
end CSL.Cmd.Poll
