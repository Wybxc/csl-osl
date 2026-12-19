import CSL.Triple

/-! Characterize progress and specified witnesses without assuming any
particular programming construct. One row may be used per requested hit. -/
namespace CSL
noncomputable section
open Classical
variable {V : Type} [Space V] {I : Type} {P Q : Ctx V} {c : Comp V}
  {q w : V → HProp V} {X : Collect V} {r : Cap V}

/-- Only safety and a row-wise bound, including groups with no exit. -/
def BoundedBy (P : Ctx V) (c : Comp V) (q : V → HProp V) :=
  ∀ ⦃r⦄, P r → ∀ ⦃x⦄, r.has x → ∀ a z, c x a z → ∃ y, z = some y ∧ row q y

/-- A single input row works for all policies. Its particular successful
exit and the time required to reach it may depend on the policy. -/
def Forces (P : Ctx V) (c : Comp V) (w : V → HProp V) :=
  ∀ ⦃r⦄, P r → ∃ x, r.has x ∧ ∀ a, ∃ y, c x a (some y) ∧ row w y

theorem Triple.boundedBy (t : Triple P c Q) (u : Q ⊢ᶜ Upper (Atom q)) : BoundedBy P c q := by
  intro r p x hx a z h
  obtain ⟨s,k,b⟩ := t.run (spread_sees r) p
  have e : spread r a (some x) := ⟨x,hx,rfl⟩
  cases z with
  | none => exact False.elim (step_safe k e h)
  | some y => exact ⟨y,rfl,upper_atom.mp (u b) ((exit_iff k y).mpr ⟨a,x,e,h⟩)⟩

/-- Otherwise take all bad pairs (x,a) at once. They still project onto
the entire input group and fail the promised hit. -/
theorem Triple.forces (t : Triple P c Q) (u : Q ⊢ᶜ Lower (Upper (Atom w))) : Forces P c w := by
  intro r p
  apply Classical.byContradiction; intro bad
  let fails (x : Row V) (a : Allocator V) := ¬ ∃ y, c x a (some y) ∧ row w y
  let A : Collect V := fun a z => ∃ x, r.has x ∧ fails x a ∧ z = some x
  have vis : Sees A r := by
    constructor
    · rintro ⟨_,_,_,_,e⟩; contradiction
    · intro x; constructor
      · rintro ⟨a,y,hy,_,e⟩; cases Option.some.inj e; exact hy
      · intro hx
        have ex : ∃ a, fails x a := by
          apply Classical.byContradiction; intro no
          exact bad ⟨x,hx,fun a => by
            apply Classical.byContradiction; intro f
            exact no ⟨a,f⟩⟩
        obtain ⟨a,f⟩ := ex
        exact ⟨a,x,hx,f,rfl⟩
  obtain ⟨s,k,b⟩ := t.run vis p
  obtain ⟨y,hy,wy⟩ := lower_upper_atom.mp (u b)
  obtain ⟨a,x,⟨v,_,f,e⟩,m⟩ := (exit_iff k y).mp hy
  cases Option.some.inj e
  exact f ⟨y,m,wy⟩

theorem Forces.witness (d : Forces P c w) (h : Sees X r) (p : P r) :
    ∃ y, observe (extend c X) (some y) ∧ row w y := by
  obtain ⟨x,hx,f⟩ := d p
  obtain ⟨a,l⟩ := origin h hx
  obtain ⟨y,v,b⟩ := f a
  exact ⟨y,⟨a,step.mpr ⟨x,l,v⟩⟩,b⟩

theorem Triple.of_bound_hit (e : BoundedBy P c q) (d : Forces P c w) :
    Triple P c (Both (Upper (Atom q)) (Lower (Upper (Atom w)))) := by
  rintro X ⟨r,h,p⟩
  obtain ⟨y,k,b⟩ := d.witness h p
  let s : Cap V := ⟨fun v => observe (extend c X) (some v),y,k⟩
  have o : Sees (extend c X) s := by
    refine ⟨safe_extend h ?_,fun _ => Iff.rfl⟩
    intro a x hx f
    obtain ⟨_,bad,_⟩ := e p (seen h hx) a none f; contradiction
  refine ⟨s,o,upper_atom.mpr ?_,lower_upper_atom.mpr ⟨y,k,b⟩⟩
  intro v hv
  obtain ⟨a,x,hx,z⟩ := (exit_iff o v).mp hv
  obtain ⟨j,hj,qj⟩ := e p (seen h hx) a _ z
  cases Option.some.inj hj; exact qj

theorem triple_upper_atom_iff : Triple P c (Upper (Atom q)) ↔ BoundedBy P c q ∧ Forces P c q := by
  constructor
  · intro t
    refine ⟨t.boundedBy (fun _ e => e),t.forces ?_⟩
    intro r e; obtain ⟨x,h⟩ := r.live
    exact lower_upper_atom.mpr ⟨x,h,upper_atom.mp e h⟩
  · exact fun h => (Triple.of_bound_hit h.1 h.2).weaken (fun _ e => e.1)

/-- An arbitrary nonempty family of requested tests. Different tests may
use different guaranteed input rows. -/
theorem coverage_iff [Nonempty I] (W : I → V → HProp V) :
    Triple P c (Both (Upper (Atom q)) (AllOf fun i => Lower (Upper (Atom (W i))))) ↔
      BoundedBy P c q ∧ ∀ i, Forces P c (W i) := by
  constructor
  · exact fun t => ⟨t.boundedBy (fun _ h => h.1),fun i => t.forces (fun _ h => h.2 i)⟩
  · rintro ⟨e,d⟩ X ⟨r,h,p⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨s,m,b,_⟩ := (Triple.of_bound_hit e (d i)).run h p
    refine ⟨s,m,b,fun j => ?_⟩
    obtain ⟨y,hy,v⟩ := (d j).witness h p
    exact lower_upper_atom.mpr ⟨y,(m.mem y).mp hy,v⟩

theorem triple_atom_iff (s : Cap V) :
    Triple P c (Atom (Function.curry s.has)) ↔ BoundedBy P c (Function.curry s.has) ∧
      ∀ y, s.has y → Forces P c (fun v h => (v,h) = y) := by
  constructor
  · intro t
    exact ⟨t.boundedBy (fun _ e => upper_atom.mpr (fun y h => (e y).mp h)),
      fun y hy => t.forces (fun _ e => lower_upper_atom.mpr ⟨y,(e y).mpr hy,rfl⟩)⟩
  · rintro ⟨e,d⟩ X ⟨r,h,p⟩
    obtain ⟨u,hu⟩ := s.live
    obtain ⟨v,m,b,_⟩ := (Triple.of_bound_hit e (d u hu)).run h p
    refine ⟨v,m,fun y => ⟨fun hy => upper_atom.mp b hy,?_⟩⟩
    intro hy
    obtain ⟨z,k,g⟩ := (d y hy).witness h p
    change z = y at g
    exact g ▸ (m.mem _).mp k

end
end CSL
