import CSL.Primitives

/-! Construct executions with just one allocator. These provide counterexamples
to universal triples without changing the semantics of Triple. -/
namespace CSL
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- Choose a specified address when it is free. Otherwise all fresh addresses
remain available, making the policy total on *every* finite heap. -/
def prefer (pick : Heap Loc → Loc) : Allocator Loc where
  offers h p := if h.get (pick h) = none then p = pick h else h.get p = none
  ready h := by
    by_cases b : h.get (pick h) = none
    · exact ⟨pick h,by simp [b]⟩
    · simpa [b] using h.fresh
  clear := by
    intro h p
    split
    · rintro rfl; assumption
    · exact id

@[simp] theorem prefer_free {pick : Heap Loc → Loc} {h : Heap Loc}
    (e : h.get (pick h) = none) (p : Loc) :
    (prefer pick).offers h p ↔ p = pick h := by simp [prefer,e]

section
variable {S : Type} {c : Comp Loc S} {P Q : Group S → Prop}

def fixed (a : Allocator Loc) (r : Group S) : Collect Loc S :=
  fun b z => b = a ∧ ∃ x, r.has x ∧ z = some x

theorem fixed_sees (a : Allocator Loc) (r : Group S) : Sees (fixed a r) r := by
  constructor
  · rintro ⟨_,_,_,_,b⟩; contradiction
  · intro x
    constructor
    · rintro ⟨_,_,y,hy,e⟩
      cases Option.some.inj e
      exact hy
    · exact fun h => ⟨a,rfl,x,h,rfl⟩

/-- A singleton at one source recovers the complete pointwise outcome,
even in the presence of faults. -/
theorem observe_fixed_one (k : Comp Loc S) (a : Allocator Loc) (x : S) :
    observe (extend k (fixed a (Group.one x))) = k x a := by
  funext z; apply propext
  constructor
  · rintro ⟨b,t⟩
    rcases (Outcome.bind_mem ..).mp t with ⟨_,_,_,_,q⟩|⟨_,⟨rfl,_,rfl,q⟩,v⟩
    · cases q
    · cases Option.some.inj q; exact v
  · exact fun t => ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨x,⟨rfl,x,rfl,rfl⟩,t⟩)⟩

theorem fixed_exit {a : Allocator Loc} {r s : Group S}
    (h : Sees (extend c (fixed a r)) s) (y : S) :
    s.has y ↔ ∃ x, r.has x ∧ c x a (some y) := by
  rw [exit_iff h]
  constructor
  · rintro ⟨_,x,⟨rfl,z,hz,e⟩,hy⟩
    cases Option.some.inj e
    exact ⟨x,hz,hy⟩
  · rintro ⟨x,hx,b⟩
    exact ⟨a,x,⟨rfl,x,hx,rfl⟩,b⟩

/-- A single starting state can be tested under any particular allocator. -/
theorem Triple.test (t : Triple P c Q) (a : Allocator Loc) (x : S)
    (p : P (Group.one x)) :
    ∃ s, Represents (c x a) s ∧ Q s := by
  obtain ⟨s,h,q⟩ := t.run (fixed_sees a _) p
  refine ⟨s,⟨step_safe h (x := x) (a := a) ⟨rfl,x,rfl,rfl⟩,?_⟩,q⟩
  intro y; rw [fixed_exit h]
  exact ⟨fun z => ⟨x,rfl,z⟩,by rintro ⟨_,rfl,z⟩; exact z⟩

theorem Triple.force {x y : S} (t : Triple P c Q) (a : Allocator Loc)
    (p : P (Group.one x)) (eval : ∀ z, c x a z ↔ z = some y) :
    Q (Group.one y) := by
  obtain ⟨s,h,q⟩ := t.test a x p
  have e : s = Group.one y := by
    apply Group.ext
    intro z; rw [← h.mem,eval]
    exact Option.some.injEq _ _ |>.to_iff
  exact e ▸ q

theorem Triple.progress {x : S} (t : Triple P c Q) (a : Allocator Loc)
    (p : P (Group.one x)) : ∃ y, c x a (some y) := by
  obtain ⟨s,h,_⟩ := t.test a x p
  obtain ⟨y,hy⟩ := s.live
  exact ⟨y,(h.mem y).mpr hy⟩

end

variable {c : Comp Loc}

/-- A singleton lower bound at a singleton input keeps both the
specified witness and the fault check. Other normal rows are allowed. -/
theorem lower_point_iff {x y : Row Loc} :
    Triple (AtRow x) c (Lower (AtRow y)) ↔ ∀ a, ¬ c x a none ∧ c x a (some y) := by
  constructor
  · intro t a
    obtain ⟨s,g,w⟩ := t.test a x (fun _ => Iff.rfl)
    exact ⟨g.1,(g.mem _).mpr (lower_atRow.mp w)⟩
  · rintro u X ⟨r,e,h⟩
    obtain ⟨a,g⟩ := origin e ((h x).mpr rfl)
    have w : observe (extend c X) (some y) := ⟨a,step.mpr ⟨x,g,(u a).2⟩⟩
    refine ⟨⟨fun p => observe (extend c X) (some p),y,w⟩,⟨safe_extend e ?_,fun _ => Iff.rfl⟩,
      lower_atRow.mpr w⟩
    intro b z m
    have eq : z = x := (h z).mp (seen e m)
    exact eq.symm ▸ (u b).1

end
end CSL
