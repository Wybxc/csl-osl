import CSL.JointCoverage
import CSL.Reachability

/-! Moving a joint obligation through a public cut. One may select
a different sufficient premise at different visible inputs. At a
single visible input the selected premise must work for *all* its
indexings. No test changes the computation. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {f g : Comp Loc}

/-- If failures of Q survive merging, a conjunction of upward
closed tests implying Q can be reduced to a single test. The
entrance may be exact, or any other union-closed assertion. -/
theorem Triple.one_premise [Nonempty I] {A : I → Ctx Loc}
    (t : Triple P g (fun s => (∀ i, A i s) → Q s))
    (h : Fusion P ⊢ᶜ P) (k : Fusion (Neg Q) ⊢ᶜ Neg Q)
    (up : ∀ i s r, s ≤ r → A i s → A i r) :
    ∃ i, Triple P g (fun s => A i s → Q s) := by
  have valid := t.weaken (Q' := fun _ => True) (fun _ _ => trivial)
  apply Classical.byContradiction; intro fail
  have one (i : I) : ∃ s, Reach P g s ∧ A i s ∧ ¬ Q s := by
    apply Classical.byContradiction; intro no
    apply fail
    exact ⟨i,triple_iff_reach.mpr ⟨valid,fun s m a =>
      Classical.byContradiction fun b => no ⟨s,m,a,b⟩⟩⟩
  obtain ⟨s,c⟩ := Classical.axiomOfChoice one
  have out : Reach P g (Group.merge s) := reach_fusion h ⟨I,inferInstance,s,rfl,fun i => (c i).1⟩
  have miss : ¬ Q (Group.merge s) := k ⟨I,inferInstance,s,rfl,fun i => (c i).2.2⟩
  exact miss (reach_le t out (fun i => up i _ _ (fun _ u => ⟨i,u⟩) (c i).2.1))

/-- Necessity already follows from identity on an upper atom. For
every row of a proposed union, a failure containing this row is
a separate objection to choosing it as the sufficient premise. -/
theorem one_premise_iff :
    (Fusion (Neg Q) ⊢ᶜ Neg Q) ↔
    ∀ (I : Type) (_ : Nonempty I) (A : I → Value Loc → HProp Loc)
      (P : Ctx Loc) (g : Comp Loc), (Fusion P ⊢ᶜ P) →
      Triple P g (fun s => (∀ i, Lower (Upper (Atom (A i))) s) → Q s) →
      ∃ i, Triple P g (fun s => Lower (Upper (Atom (A i))) s → Q s) := by
  constructor
  · intro k I ne A P g h t
    letI : Nonempty I := ne
    apply t.one_premise (A := fun i => Lower (Upper (Atom (A i)))) h k
    intro i s r d u
    obtain ⟨y,m,e⟩ := lower_upper_atom.mp u
    exact lower_upper_atom.mpr ⟨y,d m,e⟩
  · intro all r m a
    let J := {x // r.has x}
    obtain ⟨x,p⟩ := r.live
    let A : J → Value Loc → HProp Loc := fun i v l => (v,l) = i.val
    let U := Upper (Atom (Function.curry r.has))
    have h : Triple U (CSL.ret id) (fun s => (∀ i, Lower (Upper (Atom (A i))) s) → Q s) := by
      apply (Triple.identity U).weaken
      intro s u hits
      have d : s ≤ r := upper_atom.mp u
      have eq : s = r := by
        apply Group.eq_of_incl d
        intro y e
        obtain ⟨z,n,w⟩ := lower_upper_atom.mp (hits ⟨y,e⟩)
        have b : z = y := w
        exact b ▸ n
      exact eq.symm ▸ a
    have closed : Fusion U ⊢ᶜ U := by unfold U; rw [fusion_upper_atom]; exact fun _ e => e
    obtain ⟨i,t⟩ := all J ⟨⟨x,p⟩⟩ A U _ closed h
    obtain ⟨s,d,n,hit⟩ := fusion_iff_tests.mp m (A i) (lower_upper_atom.mpr ⟨_,i.property,rfl⟩)
    have le := triple_iff_wp.mp t
    rw [wp_identity] at le
    exact n (le (upper_atom.mpr d) hit)

/-- A hit has union-closed failure. Choosing a single premise may
depend on the whole visible input group. -/
theorem wp_joint [Nonempty I] (A : I → Value Loc → HProp Loc)
    (B : Value Loc → HProp Loc) (g : Comp Loc) :
    wp g (fun r => (∀ i, Lower (Upper (Atom (A i))) r) → Lower (Upper (Atom B)) r) =
    Alt fun i => wp g (fun r => Lower (Upper (Atom (A i))) r → Lower (Upper (Atom B)) r) := by
  funext r; apply propext
  constructor
  · intro t
    apply one_premise_iff.mp _ I inferInstance A (Atom (Function.curry r.has)) g _ t
    · rintro _ ⟨J,_,s,rfl,h⟩ hit
      obtain ⟨y,⟨j,m⟩,u⟩ := lower_upper_atom.mp hit
      exact h j (lower_upper_atom.mpr ⟨y,m,u⟩)
    · rw [fusion_atom]; exact fun _ e => e
  · rintro ⟨i,t⟩
    exact Triple.weaken t (fun _ u hits => u (hits i))


/-- The producer selects one of the intermediate contracts on a whole
group. The client proves one hit implication under each contract.
No extra program branch or special treatment of silent rows is needed. -/
theorem joint_implication_cut [Nonempty I] (A : I → Value Loc → HProp Loc)
    (B : Value Loc → HProp Loc) :
    HasCut P f g (fun s => (∀ i, Lower (Upper (Atom (A i))) s) → Lower (Upper (Atom B)) s) ↔
    ∃ M : I → Ctx Loc, Triple P f (Alt M) ∧ ∀ i, (Fusion (M i) ⊢ᶜ M i) ∧
      Triple (M i) g (fun s => Lower (Upper (Atom (A i))) s → Lower (Upper (Atom B)) s) := by
  let R := fun i s => Lower (Upper (Atom (A i))) s → Lower (Upper (Atom B)) s
  constructor
  · intro t
    have u := cut_iff_wp.mp t
    rw [wp_joint] at u
    refine ⟨fun i => wp g (R i),u,?_⟩
    intro i
    have c : Fusion (R i) ⊢ᶜ R i := by
      rintro _ ⟨J,_,s,rfl,h⟩ hit
      obtain ⟨x,⟨j,m⟩,a⟩ := lower_upper_atom.mp hit
      obtain ⟨y,n,b⟩ := lower_upper_atom.mp (h j (lower_upper_atom.mpr ⟨x,m,a⟩))
      exact lower_upper_atom.mpr ⟨y,⟨j,n⟩,b⟩
    exact ⟨closed_unit_iff.mp ((closed_unit_iff.mpr c).wp g),triple_iff_wp.mpr (fun _ e => e)⟩
  · rintro ⟨M,t,u⟩
    exact ⟨Alt M,t,Triple.alt (fun i => (u i).2.weaken (fun _ h a => h (a i)))⟩

/-- Each consequence can use its own intermediate. All producer
contracts hold on the *same* observed group. For unrestricted Q one
can take I to be the row type, by all_covers_iff. -/
theorem cut_by_implications [Nonempty I] (q : ClosedUnderCovers I Q) :
    HasCut P f g Q ↔
    ∀ (A : I → Value Loc → HProp Loc) (B : Value Loc → HProp Loc),
      (Q ⊢ᶜ fun s => (∀ i, Lower (Upper (Atom (A i))) s) → Lower (Upper (Atom B)) s) →
      ∃ M : I → Ctx Loc, Triple P f (Alt M) ∧ ∀ i, (Fusion (M i) ⊢ᶜ M i) ∧
        Triple (M i) g (fun s => Lower (Upper (Atom (A i))) s → Lower (Upper (Atom B)) s) := by
  constructor
  · rintro ⟨M,u,v⟩ A B h
    exact (joint_implication_cut A B).mp ⟨M,u,v.weaken h⟩
  · intro tests
    have obtainCut := fun A B imp => cut_iff_wp.mp ((joint_implication_cut A B).mpr (tests A B imp))
    obtain ⟨i⟩ := ‹Nonempty I›
    have ok := obtainCut (fun _ _ => emp) (fun _ => emp) (fun _ _ e => e i)
    apply cut_iff_wp.mpr
    intro X h
    obtain ⟨m,e,t⟩ := ok X h
    refine ⟨m,e,wp_iff.mpr ?_⟩
    intro Y k
    obtain ⟨s,w,_⟩ := wp_iff.mp t Y k
    refine ⟨s,w,q s ((cover_iff_implications ..).mpr ?_)⟩
    intro A B imp
    have p := (sat_iff e _).mp (obtainCut A B imp X h)
    exact (sat_iff w _).mp (wp_iff.mp p Y k)

end
end CSL
