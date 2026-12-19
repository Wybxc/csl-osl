import CSL.RelayCases
import CSL.Boundaries
import CSL.Blind

/-! Compatibility tests for the public assertions and derived rules.
The examples include arbitrary semantic row predicates and dynamic
address checks at the boundary between values and heap locations. -/
namespace CSL
noncomputable section
set_option warningAsError true
variable {V I : Type} [Space V] {P Q : Ctx V} {c : Comp V}
  (p q : Row V → Prop) (r : Cap V)

-- Currying is definitional in both directions, also on an empty predicate.
example : row (Function.curry p) = p := rfl
example (φ : V → HProp V) : Function.curry (row φ) = φ := rfl
example : Atom (Function.curry p) r ↔ ∀ x, r.has x ↔ p x := atom_curry p r
example : Upper (Atom (Function.curry p)) r ↔ ∀ ⦃x⦄, r.has x → p x := upper_atom
example : Lower (Upper (Atom (Function.curry p))) r ↔ ∃ x, r.has x ∧ p x :=
  lower_upper_atom
example : Lower (Atom (Function.curry p)) r ↔
    (∃ x, p x) ∧ ∀ x, p x → r.has x := lower_atom
example : Cond (Function.curry p) P r ↔
    ∀ s : Cap V, (∀ x, s.has x ↔ r.has x ∧ p x) → P s := Iff.rfl
example : Tight (Atom (Function.curry p)) := tight_atom _
example (x : Row V) : Lower (AtRow x) = Lower (Upper (AtRow x)) := by rw [upper_atRow]

-- Binary contributions may overlap. The index of fusion is nonempty.
example : Plus P Q r ↔ ∃ s t, r = s.union t ∧ P s ∧ Q t := plus_iff
example : Plus P Q = SumOf (fun b : Bool => if b then P else Q) := by
  unfold Plus; congr 1; funext b; cases b <;> rfl
example : Fusion P r ↔ ∃ (J : Type) (_ : Nonempty J) (s : J → Cap V),
    r = Group.merge s ∧ ∀ i, P (s i) := Iff.rfl
example (k : Comp V) : either c k = choice (fun b : Bool => if b then c else k) := by
  unfold either; congr 1; funext b; cases b <;> rfl

-- Old proof obligations recovered from the public modal statements.
example (t : Triple P c Q) (need : P ⊢ᶜ Lower (Upper (Atom (Function.curry p))))
    (u : Triple (Upper (Atom (Function.curry p))) c (Lower (Upper (Atom (Function.curry q))))) :
    Triple P c (Both Q (Lower (Upper (Atom (Function.curry q))))) :=
  t.focusLower need u
example : Triple P c (Upper (Atom (Function.curry p))) ↔
    BoundedBy P c (Function.curry p) ∧ Forces P c (Function.curry p) :=
  triple_upper_atom_iff
example (s : Cap V) : Triple P c (Atom (Function.curry s.has)) ↔
    BoundedBy P c (Function.curry s.has) ∧
    ∀ y, s.has y → Forces P c (Function.curry (fun z => z = y)) := triple_atom_iff s
example (t : Triple P c Q) (hc : Prog c) (T : Group (Heap V)) :
    Triple (Sep P (· = T)) c (fun s => ∃ Z u, Columns Q T Z s u) := t.columns hc T
example (F : HProp V) : Resource F (Upper (Atom (Function.curry p))) r ↔
    ∀ ⦃z⦄, r.has z → ∃ x f, x.2.disj f ∧ F f ∧ p x ∧ z = attach x f := by
  rw [resource_upper_atom,upper_atom]
  constructor
  · intro e z hz
    obtain ⟨l,f,d,m,t,b⟩ := e hz
    exact ⟨(z.1,l),f,d,b,t,Prod.ext rfl m⟩
  · intro e z hz
    obtain ⟨x,f,d,b,t,rfl⟩ := e hz
    exact ⟨x.2,f,d,rfl,t,b⟩

open Receipt
example (h : Heap Word) (b : Bool) (x : Row Word) :
    row (reports (· = h) b) x ↔ x.1.accepted = b ∧ x.2 = h := Iff.rfl
example (h : Heap Word) (s : Cap Word) : replies (· = h) s ↔
    (∀ ⦃x⦄, s.has x → x.2 = h) ∧ ∀ b, ∃ x, s.has x ∧ x.1.accepted = b ∧ x.2 = h := by
  rw [replies_iff]; simp only [upper_atom,lower_upper_atom]; rfl
example (b : Bool) : bit b = (⟨b,0⟩ : Word) := rfl
example (w : Word) : waiting w = !w.accepted := rfl
example (p : Addr) (b : Bool) (x : Row Word) :
    Gate.flagged p b x.2 ↔ x.2.get p = some (⟨b,0⟩ : Word) := Iff.rfl
example (s : Cap Word) : Queue.batch s ↔
    (∀ ⦃x⦄, s.has x → x = Queue.state Queue.start ∨ x = Queue.state Queue.parked) ∧
    ∃ x, s.has x ∧ x = Queue.state Queue.start := by
  unfold Queue.batch Both
  rw [upper_atom,lower_atRow,exists_eq_right]
  rfl
example (h : Heap Word) (s : Cap Word) : Requery.agrees h s ↔
    (∀ ⦃x⦄, s.has x → ∃ b, x = (bit b,h)) ∧ ∃ x, s.has x ∧ x = (bit true,h) := by
  unfold Requery.agrees Both
  rw [upper_atom,lower_atRow,exists_eq_right]
  rfl

-- Public rules have no location hypothesis or extra address quantifier.
example (w : V) : Triple (UnitAtom emp) (alloc w) (Upper (Atom fun v => pt v w)) := by
  rw [unit_emp]; exact Triple.alloc w _
example (p w : V) : Triple (UnitAtom (pt p w)) (read p)
    (Atom (fun v h => v = w ∧ pt p w h)) := Triple.read p w _
example (p old w : V) : Triple (UnitAtom (pt p old)) (write p w)
    (UnitAtom (pt p w)) := Triple.write p old w _
example (p w : V) : Triple (UnitAtom (pt p w)) (free p) (UnitAtom emp) :=
  Triple.free p w _
example (w : V) : Triple (Upper (Atom fun p => pt p w)) (input read)
    (Upper (Atom fun v h => v = w ∧ ∃ p : V, pt p w h)) := Triple.readInput w

namespace Counterexample

theorem invalid_access {p : V} (bad : ¬ Space.address p) (w : V)
    (x : Row V) (a : Allocator V) (z) :
    ¬ pt p w x.2 ∧ (read p x a z ↔ z = none) ∧
      (write p w x a z ↔ z = none) ∧ (free p x a z ↔ z = none) := by
  refine ⟨fun h => bad (pt_address h),?_⟩
  simp only [read,write,free,access_invalid bad,iff_self,and_self]

theorem missing_access (p : Loc V) (v w : V) (h : Heap V) (miss : h.get p = none)
    (a : Allocator V) (z) :
    (read p.val (v,h) a z ↔ z = none) ∧ (write p.val w (v,h) a z ↔ z = none) ∧
      (free p.val (v,h) a z ↔ z = none) := by
  simp only [read,write,free,access_missing miss,iff_self,and_self]

theorem read_after_free (p : Loc V) (v w : V) (h : Heap V) (hit : h.get p = some w)
    (a : Allocator V) (z) :
    (free p.val ;; read p.val) (v,h) a z ↔ z = none := by
  rw [seq_single (y := (Space.unit,h.put p none)) _ (access_hit hit _ v a)]
  exact (missing_access p Space.unit w _ (Heap.get_put ..) a z).1

/-- The choice contains exactly one normal result and fault. Even a trivial
postcondition cannot turn this into a valid triple. -/
theorem invalid_choice {p : V} (bad : ¬ Space.address p) (w : V)
    (h : Heap V) (Q : Ctx V) :
    let k := either (constVal w) (input read)
    Prog k ∧ (∀ a z, k (p,h) a z ↔ z = some (w,h) ∨ z = none) ∧
    ¬ Triple (AtRow (p,h)) k Q := by
  intro k
  have e (a z) : k (p,h) a z ↔ z = some (w,h) ∨ z = none := by
    have invalid := (invalid_access bad w (p,h) a z).2.1
    constructor
    · rintro ⟨b,t⟩
      cases b
      · exact .inr (invalid.mp t)
      · exact .inl t
    · rintro (t|t)
      · exact ⟨true,t⟩
      · exact ⟨false,invalid.mpr t⟩
  refine ⟨.either (.constVal _) (.input Prog.read),e,?_⟩
  intro t
  obtain ⟨_,s,_⟩ := t.test Allocator.allFree _ (fun _ => Iff.rfl)
  exact s.safe ((e _ _).mpr (.inr rfl))

-- This concrete space has both invalid values and genuine addresses.
example (n : Nat) (w : Word) (Q : Ctx Word) :
    ¬ Triple (AtRow (entry n true,Heap.emp)) (either (constVal w) (input read)) Q :=
  (invalid_choice (p := entry n true) (by change true ≠ false; decide) w Heap.emp Q).2.2

end Counterexample
end
end CSL
