import CSL.Capability

/-! A control experiment for let. Every call returns a nonempty set.
There is no implicit parameter, heap operation, fault or empty outcome.
The input and output types can be plain values or explicit tuples. -/
namespace CSL.Total
noncomputable section
variable {X A B : Type}

/-- Direct image under a total, possibly multivalued map. -/
def run (f : X → Group A) (r : Group X) : Group A :=
  ⟨fun y => ∃ x, r.has x ∧ (f x).has y, by
    obtain ⟨x,h⟩ := r.live
    obtain ⟨y,t⟩ := (f x).live
    exact ⟨y,x,h,t⟩⟩

@[simp] theorem run_one (f : X → Group A) (x : X) : run f (.one x) = f x := by
  ext y
  simp [run,Group.one]

theorem run_bind (f : X → Group A) (g : A → Group B) (r : Group X) :
    run (fun x => run g (f x)) r = run g (run f r) := by
  ext y
  constructor
  · rintro ⟨x,h,z,t,u⟩
    exact ⟨z,⟨x,h,t⟩,u⟩
  · rintro ⟨z,⟨x,h,t⟩,u⟩
    exact ⟨x,h,z,t,u⟩

/-- Transfer of exact posts on singleton inputs already forces equality.
A failure to factor a particular cut does not refute congruence. -/
theorem singleton_theory_iff {f g : X → Group A} :
    (∀ x (q : A → Prop), (∀ y, (run f (.one x)).has y ↔ q y) →
      ∀ y, (run g (.one x)).has y ↔ q y) ↔ f = g := by
  simp only [run_one]
  constructor
  · intro transfer
    funext x
    exact (Group.ext (transfer x (f x).has (fun _ => Iff.rfl))).symm
  · rintro rfl x q h
    exact h

/-- With no second coordinate, the actual support J is the entire
intermediate group. An exact dependent post for each x can be hidden
row by row. The outer predicate still ranges over possible supports. -/
theorem hiding_iff (P : Group X → Prop) (Q : Group B → Prop)
    (f : X → Group A) (g : A → Group B) :
    (∀ r, P r → Q (run g (run f r))) ↔
    ∃ (T : Group A → Prop) (D : A → B → Prop),
      (∀ r, P r → T (run f r)) ∧
      (∀ x y, (g x).has y ↔ D x y) ∧
      ∀ J, T J → ∀ s : Group B, (∀ y, s.has y ↔ ∃ x, J.has x ∧ D x y) → Q s := by
  constructor
  · intro t
    refine ⟨fun J => ∃ r, P r ∧ J = run f r,fun x => (g x).has,
      fun r h => ⟨r,h,rfl⟩,fun _ _ => Iff.rfl,?_⟩
    rintro _ ⟨r,h,rfl⟩ s e
    have eq : s = run g (run f r) := Group.ext e
    exact eq.symm ▸ t r h
  · rintro ⟨T,D,pre,post,hide⟩ r h
    apply hide _ (pre r h)
    intro y
    exact exists_congr fun x => and_congr_right fun _ => post x y

/-- Completeness of demanding the same final predicate at every branch
of every nonempty choice is exactly downward closure on nonempty groups. -/
theorem common_complete_iff (Q : Group B → Prop) :
    (∀ (I : Type) [Nonempty I] (k : I → Group B), Q (Group.merge k) → ∀ i, Q (k i)) ↔
      ∀ s t : Group B, s ≤ t → Q t → Q s := by
  constructor
  · intro all s t sub h
    let k (i : Bool) := cond i s t
    have e : Group.merge k = t := by
      apply Group.eq_of_incl
      · rintro _ ⟨i,m⟩
        cases i
        · exact m
        · exact sub m
      · exact fun _ m => ⟨false,m⟩
    exact all Bool k (e.symm ▸ h) true
  · intro down I _ k h i
    exact down (k i) (Group.merge k) (fun _ m => ⟨i,m⟩) h

/-- Soundness and completeness together force a universal row predicate.
The quantification over choices of arbitrarily large support matters. -/
theorem common_iff_upper (Q : Group B → Prop) :
    (∀ (I : Type) [Nonempty I] (k : I → Group B), Q (Group.merge k) ↔ ∀ i, Q (k i)) ↔
      ∃ p : B → Prop, ∀ s, Q s ↔ ∀ y, s.has y → p y := by
  constructor
  · intro t
    refine ⟨fun y => Q (.one y),?_⟩
    intro s
    let I := {y // s.has y}
    obtain ⟨b,m⟩ := s.live
    letI : Nonempty I := ⟨⟨b,m⟩⟩
    let k (i : I) := Group.one i.val
    have e : Group.merge k = s := by
      ext y
      constructor
      · rintro ⟨i,u⟩
        exact (show y = i.val from u).symm ▸ i.property
      · exact fun h => ⟨⟨y,h⟩,rfl⟩
    have u := t I k
    rw [e] at u
    exact u.trans ⟨fun h y a => h ⟨y,a⟩, fun h i => h i.val i.property⟩
  · rintro ⟨p,h⟩ I _ k
    simp only [h]
    constructor
    · exact fun a i y m => a y ⟨i,m⟩
    · rintro a y ⟨i,m⟩
      exact a i y m


section
variable {I H : Type} [Nonempty I]

/-- Fix the support I of the actual intermediate values. E describes the
possible tables of nonempty fibers. Each isolated call may have an arbitrary
postcondition D i. Hiding is union, followed by arbitrary consequence.
The criterion tests the *suffix*, not equality with a chosen invariant. -/
theorem dependent_iff (E : (I → Group H) → Prop) (g : I → H → Group B)
    (Q : Group B → Prop) :
    (∃ (M : I → Group H → Prop) (D : I → Group B → Prop),
      (∀ r, E r → ∀ i, M i (r i)) ∧
      (∀ i s, M i s → D i (run (g i) s)) ∧
      ∀ t : I → Group B, (∀ i, D i (t i)) → Q (Group.merge t)) ↔
    ∀ r : I → Group H, (∀ i, ∃ s, E s ∧ s i = r i) →
      Q (Group.merge fun i => run (g i) (r i)) := by
  constructor
  · rintro ⟨M,D,head,body,hide⟩ r pieces
    apply hide
    intro i
    obtain ⟨s,h,e⟩ := pieces i
    rw [← e]
    exact body i _ (head s h i)
  · intro all
    let M (i : I) (u : Group H) := ∃ s, E s ∧ s i = u
    refine ⟨M,fun i v => ∃ u, M i u ∧ run (g i) u = v,
      fun r h i => ⟨r,h,rfl⟩,fun i s h => ⟨s,h,rfl⟩,?_⟩
    intro t ht
    obtain ⟨r,h⟩ := Classical.axiomOfChoice ht
    have eq : (fun i => run (g i) (r i)) = t := funext fun i => (h i).2
    rw [← eq]
    exact all r fun i => (h i).1

/-- A shared argument is sufficient exactly when the reachable tables can
be assigned to cases that tolerate all within-case recombinations. The
case need not describe a table exactly and cases may overlap. -/
theorem shared_iff (A : Type) (E : (I → Group H) → Prop) (g : I → H → Group B)
    (Q : Group B → Prop) :
    (∃ (M : A → I → Group H → Prop) (D : A → I → Group B → Prop),
      (∀ r, E r → ∃ a, ∀ i, M a i (r i)) ∧
      (∀ a i s, M a i s → D a i (run (g i) s)) ∧
      ∀ a (t : I → Group B), (∀ i, D a i (t i)) → Q (Group.merge t)) ↔
    ∃ C : A → (I → Group H) → Prop, (∀ r, E r → ∃ a, C a r) ∧
      ∀ a (r : I → Group H), (∀ i, ∃ s, C a s ∧ s i = r i) →
        Q (Group.merge fun i => run (g i) (r i)) := by
  constructor
  · rintro ⟨M,D,head,body,hide⟩
    refine ⟨fun a r => ∀ i, M a i (r i),head,?_⟩
    intro a
    exact (dependent_iff _ g Q).mp ⟨M a,D a,fun _ h => h,body a,hide a⟩
  · rintro ⟨C,cover,good⟩
    obtain ⟨M,h⟩ := Classical.axiomOfChoice fun a => (dependent_iff (C a) g Q).mpr (good a)
    obtain ⟨D,d⟩ := Classical.axiomOfChoice h
    refine ⟨M,D,?_,fun a => (d a).2.1,fun a => (d a).2.2⟩
    intro r e
    obtain ⟨a,u⟩ := cover r e
    exact ⟨a,(d a).1 r u⟩

end

end
end CSL.Total
