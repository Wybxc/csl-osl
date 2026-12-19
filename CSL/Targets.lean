import CSL.Total

/-! For required hits the independent-cut test reduces to choosing
which label supplies each hit. Everything here is total. The labels,
input data, and results live in arbitrary types. -/
namespace CSL.Total
noncomputable section
variable {I H B D : Type} [Nonempty I]

/-- The upper bound is checked on actual rows. In each case the label
for a given target must work for all tables in that case. The label may
vary with the target and the successful output need not be fixed. -/
theorem targets_iff (A : Type) (E : (I → Group H) → Prop)
    (g : I → H → Group B) (p : B → Prop) (w : D → B → Prop) :
    (∃ (M : A → I → Group H → Prop) (U : A → I → Group B → Prop),
      (∀ r, E r → ∃ a, ∀ i, M a i (r i)) ∧
      (∀ a i s, M a i s → U a i (run (g i) s)) ∧
      ∀ a (t : I → Group B), (∀ i, U a i (t i)) →
        (∀ y, (Group.merge t).has y → p y) ∧
        ∀ d, ∃ y, (Group.merge t).has y ∧ w d y) ↔
    (∀ r, E r → ∀ i y, (run (g i) (r i)).has y → p y) ∧
    ∃ pick : A → D → I, ∀ r, E r → ∃ a, ∀ d,
      ∃ y, (run (g (pick a d)) (r (pick a d))).has y ∧ w d y := by
  let Q (s : Group B) := (∀ y, s.has y → p y) ∧ ∀ d, ∃ y, s.has y ∧ w d y
  rw [shared_iff A E g Q]
  constructor
  · rintro ⟨C,cover,good⟩
    constructor
    · intro r e i y t
      obtain ⟨a,m⟩ := cover r e
      exact (good a r fun _ => ⟨r,m,rfl⟩).1 y ⟨i,t⟩
    · have hit (a : A) (d : D) :
          ∃ i, ∀ r, C a r → ∃ y, (run (g i) (r i)).has y ∧ w d y := by
        apply Classical.byContradiction; intro bad
        have miss (i : I) : ∃ r, C a r ∧ ¬ ∃ y, (run (g i) (r i)).has y ∧ w d y := by
          apply Classical.byContradiction; intro none
          exact bad ⟨i,fun r m => Classical.byContradiction fun no => none ⟨r,m,no⟩⟩
        obtain ⟨s,h⟩ := Classical.axiomOfChoice miss
        obtain ⟨y,⟨i,t⟩,u⟩ :=
          (good a (fun i => s i i) fun i => ⟨_,(h i).1,rfl⟩).2 d
        exact (h i).2 ⟨y,t,u⟩
      obtain ⟨pick,h⟩ := Classical.axiomOfChoice fun a => Classical.axiomOfChoice (hit a)
      refine ⟨pick,?_⟩
      intro r e
      obtain ⟨a,u⟩ := cover r e
      exact ⟨a,fun d => h a d r u⟩
  · rintro ⟨bound,pick,covered⟩
    let C (a : A) (r : I → Group H) := E r ∧
      ∀ d, ∃ y, (run (g (pick a d)) (r (pick a d))).has y ∧ w d y
    refine ⟨C,?_,?_⟩
    · intro r e
      obtain ⟨a,h⟩ := covered r e
      exact ⟨a,e,h⟩
    · intro a r pieces
      constructor
      · rintro y ⟨i,t⟩
        obtain ⟨s,m,u⟩ := pieces i
        exact bound s m.1 i y (by rw [u]; exact t)
      · intro d
        obtain ⟨s,m,u⟩ := pieces (pick a d)
        obtain ⟨y,t,e⟩ := m.2 d
        rw [u] at t
        exact ⟨y,⟨pick a d,t⟩,e⟩

/-- If choosing a label leaves the input data unchanged and all nonempty
input groups are admitted, it suffices to cover individual inputs. A
single input can then supply all the required hits for a larger group. -/
theorem label_targets_iff (A : Type) (g : I → H → Group B) (w : D → B → Prop) :
    (∃ (M : A → I → Group H → Prop) (U : A → I → Group B → Prop),
      (∀ s : Group H, ∃ a, ∀ i, M a i s) ∧
      (∀ a i s, M a i s → U a i (run (g i) s)) ∧
      ∀ a (t : I → Group B), (∀ i, U a i (t i)) →
        ∀ d, ∃ y, (Group.merge t).has y ∧ w d y) ↔
    ∃ pick : A → D → I, ∀ b, ∃ a, ∀ d, ∃ y, (g (pick a d) b).has y ∧ w d y := by
  let E (r : I → Group H) := ∃ s, r = fun _ => s
  have diag (R : (I → Group H) → Prop) :
      (∀ r, E r → R r) ↔ ∀ s, R (fun _ => s) := by
    exact ⟨fun h s => h _ ⟨s,rfl⟩,by rintro h _ ⟨s,rfl⟩; exact h s⟩
  have t := targets_iff A E g (fun _ => True) w
  simp only [diag,implies_true,true_and] at t
  rw [t]
  constructor
  · rintro ⟨pick,c⟩
    exact ⟨pick,fun b => by simpa using c (.one b)⟩
  · rintro ⟨pick,c⟩
    refine ⟨pick,?_⟩
    intro s
    obtain ⟨b,h⟩ := s.live
    obtain ⟨a,u⟩ := c b
    refine ⟨a,?_⟩
    intro d
    obtain ⟨y,m,e⟩ := u d
    exact ⟨y,⟨b,h,m⟩,e⟩


/-- Each requested answer w d can only come from the label key b d.
If all assignments of these labels occur, a single shared cut needs
one effective parameter value per assignment. -/
theorem unique_labels_iff (A : Type) (g : I → H → Group B) (w : D → B)
    (key : H → D → I) (full : ∀ k, ∃ b, key b = k)
    (one : ∀ i b d, (g i b).has (w d) ↔ key b d = i) :
    (∃ (M : A → I → Group H → Prop) (U : A → I → Group B → Prop),
      (∀ s : Group H, ∃ a, ∀ i, M a i s) ∧
      (∀ a i s, M a i s → U a i (run (g i) s)) ∧
      ∀ a (t : I → Group B), (∀ i, U a i (t i)) →
        ∀ d, (Group.merge t).has (w d)) ↔
    ∃ encode : (D → I) → A, ∀ k l, encode k = encode l → k = l := by
  classical
  have eq := label_targets_iff A g (fun d y => y = w d)
  simp only [exists_eq_right,one] at eq
  rw [eq]
  constructor
  · rintro ⟨pick,h⟩
    have onto (k : D → I) : ∃ a, k = pick a := by
      obtain ⟨b,rfl⟩ := full k
      obtain ⟨a,e⟩ := h b
      exact ⟨a,funext e⟩
    obtain ⟨encode,c⟩ := Classical.axiomOfChoice onto
    exact ⟨encode,fun k l e => (c k).trans ((congrArg pick e).trans (c l).symm)⟩
  · rintro ⟨encode,inj⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    let pick (a : A) := if h : ∃ k, encode k = a then h.choose else fun _ => i
    refine ⟨pick,fun b => ⟨encode (key b),?_⟩⟩
    have e : ∃ k, encode k = encode (key b) := ⟨_,rfl⟩
    have v : key b = pick (encode (key b)) := by
      simp only [pick,dite_eq_left e]
      exact inj _ _ e.choose_spec.symm
    exact congrFun v

end
end CSL.Total
