import CSL.Rules

/-! Characterize progress and specified witnesses without assuming any
particular programming construct. One row may be used per requested hit. -/
namespace CSL
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {I : Type} {P Q : Ctx Loc} {c : Comp Loc}
  {q w : Value Loc → HProp Loc} {X : Collect Loc} {r : Cap Loc}

/-- Only safety and a row-wise bound, including groups with no exit. -/
def BoundedBy (P : Ctx Loc) (c : Comp Loc) (q : Value Loc → HProp Loc) :=
  ∀ ⦃r⦄, P r → ∀ ⦃x⦄, r.has x → ∀ a z, c x a z → ∃ y, z = some y ∧ row q y

/-- A single input row works for all policies. Its particular successful
exit and the time required to reach it may depend on the policy. -/
def Forces (P : Ctx Loc) (c : Comp Loc) (w : Value Loc → HProp Loc) :=
  ∀ ⦃r⦄, P r → ∃ x, r.has x ∧ ∀ a, ∃ y, c x a (some y) ∧ row w y

theorem Triple.boundedBy (t : Triple P c Q) (u : Q ⊢ᶜ Upper (Atom q)) : BoundedBy P c q := by
  intro r p x hx a z h
  obtain ⟨s,k,b⟩ := t.run (spread_sees r) p
  have e : spread r a (some x) := ⟨x,hx,rfl⟩
  cases z with
  | none => exact False.elim (step_safe k e h)
  | some y => exact ⟨y,rfl,upper_atom.mp (u b) ((exit_iff k y).mpr ⟨a,x,e,h⟩)⟩

/-- Retain every policy satisfying the given condition at its own row.
This constructs one legitimate input for a public contract if every
required row has at least one policy left. -/
theorem collect_rows {D : Row Loc → Allocator Loc → Prop}
    (cover : ∀ x, r.has x → ∃ a, D x a) :
    ∃ X, Sees X r ∧ ∀ a x, X a (some x) ↔ r.has x ∧ D x a := by
  let X : Collect Loc := fun a z => ∃ x, r.has x ∧ D x a ∧ z = some x
  have e (a x) : X a (some x) ↔ r.has x ∧ D x a := by
    refine ⟨?_,fun p => ⟨x,p.1,p.2,rfl⟩⟩
    rintro ⟨y,m,n,b⟩; cases Option.some.inj b; exact ⟨m,n⟩
  refine ⟨X,⟨?_,?_⟩,e⟩
  · rintro ⟨_,_,_,_,bad⟩; cases bad
  · intro x
    constructor
    · rintro ⟨a,p⟩; exact ((e a _).mp p).1
    · intro m
      obtain ⟨a,u⟩ := cover x m
      exact ⟨a,(e a x).mpr ⟨m,u⟩⟩

/-- Otherwise take all bad pairs (x,a) at once. They still project onto
the entire input group and fail the promised hit. -/
theorem Triple.forces (t : Triple P c Q) (u : Q ⊢ᶜ Lower (Upper (Atom w))) : Forces P c w := by
  intro r p
  apply Classical.byContradiction; intro bad
  let fails (x : Row Loc) (a : Allocator Loc) := ¬ ∃ y, c x a (some y) ∧ row w y
  have cover (x) (hx : r.has x) : ∃ a, fails x a := by
    apply Classical.byContradiction; intro no
    exact bad ⟨x,hx,fun a => Classical.byContradiction fun f => no ⟨a,f⟩⟩
  obtain ⟨A,vis,e⟩ := collect_rows cover
  obtain ⟨s,k,b⟩ := t.run vis p
  obtain ⟨y,hy,wy⟩ := lower_upper_atom.mp (u b)
  obtain ⟨a,x,m,o⟩ := (exit_iff k y).mp hy
  exact ((e a x).mp m).2 ⟨y,o,wy⟩

theorem Forces.witness (d : Forces P c w) (h : Sees X r) (p : P r) :
    ∃ y, observe (extend c X) (some y) ∧ row w y := by
  obtain ⟨x,hx,f⟩ := d p
  obtain ⟨a,l⟩ := origin h hx
  obtain ⟨y,v,b⟩ := f a
  exact ⟨y,⟨a,step.mpr ⟨x,l,v⟩⟩,b⟩

/-- A safe upper bound only needs one normal outcome for each actual
indexed group. No progress assumption on the other rows is required. -/
theorem BoundedBy.triple (e : BoundedBy P c q)
    (live : ∀ ⦃X : Collect Loc⦄ ⦃r⦄, Sees X r → P r →
      ∃ y, observe (extend c X) (some y)) : Triple P c (Upper (Atom q)) := by
  rintro X ⟨r,h,p⟩
  let s : Cap Loc := ⟨fun v => observe (extend c X) (some v),live h p⟩
  have o : Sees (extend c X) s := by
    refine ⟨safe_extend h ?_,fun _ => Iff.rfl⟩
    intro a x hx f
    obtain ⟨_,bad,_⟩ := e p (seen h hx) a none f; contradiction
  refine ⟨s,o,upper_atom.mpr ?_⟩
  intro v hv
  obtain ⟨a,x,hx,z⟩ := (exit_iff o v).mp hv
  obtain ⟨j,hj,qj⟩ := e p (seen h hx) a _ z
  cases Option.some.inj hj; exact qj

theorem Triple.of_bound_hit (e : BoundedBy P c q) (d : Forces P c w) :
    Triple P c (Both (Upper (Atom q)) (Lower (Upper (Atom w)))) := by
  have live : Triple P c (Upper (Atom q)) := e.triple (by
    intro X r h p; obtain ⟨y,k,_⟩ := d.witness h p; exact ⟨y,k⟩)
  rintro X ⟨r,h,p⟩
  obtain ⟨s,o,u⟩ := live.run h p
  obtain ⟨y,k,b⟩ := d.witness h p
  exact ⟨s,o,u,lower_upper_atom.mpr ⟨y,(o.mem y).mp k,b⟩⟩

theorem triple_upper_atom_iff : Triple P c (Upper (Atom q)) ↔ BoundedBy P c q ∧ Forces P c q := by
  constructor
  · intro t
    refine ⟨t.boundedBy (fun _ e => e),t.forces ?_⟩
    intro r e; obtain ⟨x,h⟩ := r.live
    exact lower_upper_atom.mpr ⟨x,h,upper_atom.mp e h⟩
  · exact fun h => (Triple.of_bound_hit h.1 h.2).weaken (fun _ e => e.1)

/-- If a second branch already supplies progress inside the bound, the
remaining obligation is exactly safety and the same bound for the first. -/
theorem Triple.either_iff_bound {k : Comp Loc} (t : Triple P k (Upper (Atom q))) :
    Triple P (CSL.either c k) (Upper (Atom q)) ↔ BoundedBy P c q := by
  obtain ⟨bk,fk⟩ := triple_upper_atom_iff.mp t
  rw [triple_upper_atom_iff]
  constructor
  · exact fun u _ p _ hx a z h => u.1 p hx a z ((either_eval ..).mpr (.inl h))
  · intro bc
    constructor
    · intro r p x hx a z h
      exact ((either_eval ..).mp h).elim (bc p hx a z) (bk p hx a z)
    · intro r p
      obtain ⟨x,hx,d⟩ := fk p
      refine ⟨x,hx,fun a => ?_⟩
      obtain ⟨y,h,m⟩ := d a
      exact ⟨y,(either_eval ..).mpr (.inr h),m⟩

/-- Test an arbitrary safety bound with ordinary triples. Each constant
return may hide its own value, but the two exceptions are disjoint. -/
theorem boundedBy_iff_returns {u v : Value Loc} (ne : u ≠ v) :
    BoundedBy P c q ↔
      Triple P (either c (constVal u)) (Upper (Atom fun w h => q w h ∨ w = u)) ∧
      Triple P (either c (constVal v)) (Upper (Atom fun w h => q w h ∨ w = v)) := by
  have t (d : Value Loc) : Triple P (constVal d) (Upper (Atom fun w h => q w h ∨ w = d)) := by
    apply Triple.ret
    intro r _; apply upper_atom.mpr
    rintro _ ⟨_,_,rfl⟩; exact .inr rfl
  rw [(t u).either_iff_bound,(t v).either_iff_bound]
  constructor
  · intro b
    constructor <;> intro r p x hx a z h <;>
      obtain ⟨y,e,m⟩ := b p hx a z h <;> exact ⟨y,e,.inl m⟩
  · rintro ⟨l,r⟩ s p x hx a z h
    obtain ⟨y,rfl,f⟩ := l p hx a z h
    obtain ⟨w,e,g⟩ := r p hx a _ h
    cases Option.some.inj e
    refine ⟨y,rfl,?_⟩
    exact f.elim id (fun left => g.elim id (fun right => (ne (left.symm.trans right)).elim))

/-- An arbitrary nonempty family of requested tests. Different tests may
use different guaranteed input rows. -/
theorem coverage_iff [Nonempty I] (W : I → Value Loc → HProp Loc) :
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

theorem triple_atom_iff (s : Cap Loc) :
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
