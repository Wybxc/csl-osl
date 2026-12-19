import CSL.Targets

/-! The first call chooses any label i, leaving a separate input b
unchanged. Its exact reachable tables have the same group of b's in
every column. Two clients show why the goal matters for let. -/
namespace CSL.Total
noncomputable section
variable {I : Type} [Nonempty I]

/-- The prefix in ordinary powerset semantics. Its intermediate value
is a label and a passive coordinate. Neither copy examines the latter. -/
def label (b : I) : Group (I × I) :=
  ⟨fun x => x.2 = b, by obtain ⟨i⟩ := ‹Nonempty I›; exact ⟨(i,b),rfl⟩⟩

theorem label_fibers (s : Group I) (i b : I) :
    (run label s).has (i,b) ↔ s.has b := by
  simp [run,label]

/-- Return whether a chosen label matches the current input.
This can only return one Boolean for a given row. -/
def check (i b : I) : Group Bool := by
  classical
  exact .one (decide (i = b))

/-- The ordinary relational cut works. Even a single required hit is
enough to make the independent version below fail. -/
theorem match_cut :
    ∃ M : Group (I × I) → Prop, (∀ s : Group I, M (run label s)) ∧
      ∀ r, M r → (run (fun x => check x.1 x.2) r).has true := by
  refine ⟨fun r => ∃ s, ∀ i b, r.has (i,b) ↔ Group.has s b,
    fun s => ⟨s,label_fibers s⟩,?_⟩
  rintro r ⟨s,e⟩
  obtain ⟨b,u⟩ := s.live
  exact ⟨(b,b),(e _ _).mpr u,by simp [check,Group.one]⟩

/-- M and D may depend on the shared parameter and the label. As usual
the hiding obligation covers every collection of admitted output groups.
There must be at least one parameter value per possible input, even
though the final goal just asks to reach true. One such value suffices
for every group containing that input. -/
theorem match_cases_iff (A : Type) :
    (∃ (M : A → I → Group I → Prop) (D : A → I → Group Bool → Prop),
      (∀ s : Group I, ∃ a, ∀ i, M a i s) ∧
      (∀ a i u, M a i u → D a i (run (check i) u)) ∧
      ∀ a (t : I → Group Bool), (∀ i, D a i (t i)) → (Group.merge t).has true) ↔
    ∃ pick : I → A, ∀ i j, pick i = pick j → i = j := by
  classical
  have m := unique_labels_iff (I := I) A check (fun _ : Unit => true) (fun b _ => b)
    (fun k => ⟨k (),funext fun _ => rfl⟩)
    (by intro i b _; simp [check,Group.one,eq_comm])
  simp only [forall_const] at m
  rw [m]
  constructor
  · rintro ⟨encode,inj⟩
    exact ⟨fun i => encode (fun _ => i),fun i j e => congrFun
      (inj (fun _ => i) (fun _ => j) e) ()⟩
  · rintro ⟨pick,inj⟩
    exact ⟨fun k => pick (k ()),fun _ _ e => funext fun ⟨⟩ => inj _ _ e⟩

/-- The same intermediate data require no correlation if the client
returns the label and promises that every label is reachable. -/
theorem keep_label :
    ∃ (M : I → Group I → Prop) (D : I → Group I → Prop),
      (∀ s : Group I, ∀ i, M i s) ∧
      (∀ i u, M i u → D i (run (fun _ => .one i) u)) ∧
      ∀ t : I → Group I, (∀ i, D i (t i)) → ∀ j, (Group.merge t).has j := by
  refine ⟨fun _ _ => True,fun i t => t.has i,fun _ _ => trivial,?_,?_⟩
  · intro i u _
    obtain ⟨b,h⟩ := u.live
    exact ⟨b,h,rfl⟩
  · exact fun _ h j => ⟨j,h j⟩


/-- Choose which of two bits to test, and report the position as well
as agreement with the label. The required outputs are (0,true) and
(1,true). The label and position are separate nondeterministic choices. -/
def probe (i : Bool) (b : Bool → Bool) : Group (Bool × Bool) :=
  (Group.one (false,b false == i)).union (.one (true,b true == i))

private theorem probe_hit (i : Bool) (b : Bool → Bool) (d : Bool) :
    (probe i b).has (d,true) ↔ b d = i := by
  cases d <;> simp [probe,Group.one,Group.union]

/-- All four assignments are needed at a single cut, and suffice. -/
theorem probe_cases_iff (A : Type) :
    (∃ (M : A → Bool → Group (Bool → Bool) → Prop)
       (U : A → Bool → Group (Bool × Bool) → Prop),
      (∀ s, ∃ a, ∀ i, M a i s) ∧
      (∀ a i s, M a i s → U a i (run (probe i) s)) ∧
      ∀ a t, (∀ i, U a i (t i)) → ∀ d, (Group.merge t).has (d,true)) ↔
    ∃ encode : (Bool → Bool) → A, ∀ k l, encode k = encode l → k = l :=
  unique_labels_iff A probe (fun d => (d,true)) id (fun k => ⟨k,rfl⟩) probe_hit

/-- Each of the two proofs needs only the value of its own bit.
Conjunction outside the two cuts does not force a joint case split. -/
theorem probe_separate (d : Bool) :
    ∃ (M : Bool → Bool → Group (Bool → Bool) → Prop)
      (U : Bool → Bool → Group (Bool × Bool) → Prop),
      (∀ s, ∃ a, ∀ i, M a i s) ∧
      (∀ a i s, M a i s → U a i (run (probe i) s)) ∧
      ∀ a t, (∀ i, U a i (t i)) → (Group.merge t).has (d,true) := by
  have one := label_targets_iff Bool probe (fun _ : Unit => fun y => y = (d,true))
  simp only [exists_eq_right,forall_const,probe_hit] at one
  rw [one]
  exact ⟨fun i _ => i,fun b => ⟨b d,fun _ => rfl⟩⟩

end
end CSL.Total
