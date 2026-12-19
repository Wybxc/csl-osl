import CSL.Total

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
  constructor
  · rintro ⟨M,D,head,body,hide⟩
    obtain ⟨pick,h⟩ := Classical.axiomOfChoice fun i => head (.one i)
    refine ⟨pick,?_⟩
    intro i j e
    apply Classical.byContradiction; intro ne
    let b (k : I) := if k = i then j else i
    have ok (k : I) : M (pick i) k (.one (b k)) := by
      by_cases d : k = i
      · rw [e,show b k = j from ite_eq_left d]
        exact h j k
      · rw [show b k = i from ite_eq_right d]
        exact h i k
    obtain ⟨k,u⟩ := hide (pick i) _ (fun k => body _ _ _ (ok k))
    simp only [run_one] at u
    have diff : k ≠ b k := by
      by_cases d : k = i
      · subst k; simpa [b] using ne
      · simp [b,d]
    simp [check,Group.one,diff] at u
  · rintro ⟨pick,inj⟩
    refine ⟨fun a _ s => ∃ i, pick i = a ∧ s.has i,
      fun a i t => (∃ j, pick j = a) ∧ (pick i = a → t.has true),?_,?_,?_⟩
    · intro s
      obtain ⟨i,h⟩ := s.live
      exact ⟨pick i,fun _ => ⟨i,rfl,h⟩⟩
    · rintro a i u ⟨j,e,m⟩
      refine ⟨⟨j,e⟩,?_⟩
      intro h
      have eq := inj i j (h.trans e.symm)
      subst j
      exact ⟨i,m,by simp [check,Group.one]⟩
    · intro a t h
      obtain ⟨k⟩ := ‹Nonempty I›
      obtain ⟨i,m⟩ := (h k).1
      exact ⟨i,(h i).2 m⟩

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

end
end CSL.Total
