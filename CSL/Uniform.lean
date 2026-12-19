import CSL.FiniteCover

/-! Finite unfoldings of the public, effectful loop. Fuel counts outer
tests. Nested expressions retain their full denotations. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc]

/-- Approximate the source loop without reinterpreting an unexecuted
branch as a successful return. -/
def unroll (test body : Expr Loc) : Nat → Expr Loc
  | 0 => diverge
  | n+1 => ifThenElse test (thenDo body (unroll test body n)) unit

private theorem unroll_eval (t e : Expr Loc) (i : Nat) (ρ : Nat → Value Loc) :
    ((whileDo t e).eval i ρ).run = choice (fun n => ((unroll t e n).eval i ρ).run) :=
  (Raw.while_approximants (t.eval i ρ) (e.eval i ρ)
    (fun n => ((unroll t e n).eval i ρ).run) rfl (fun _ => rfl)).2

private theorem unroll_step (t e : Expr Loc) (i : Nat) (ρ : Nat → Value Loc) (n : Nat) :
    Below ((unroll t e n).eval i ρ).run ((unroll t e (n+1)).eval i ρ).run := by
  induction n with
  | zero => exact fun _ _ _ u => False.elim u
  | succ n ih => exact Raw.whileStep_mono (t.eval i ρ) (e.eval i ρ) ih

variable (t e : Var → Expr Loc)

/-- The input remains a lexical parameter across all iterations. -/
theorem unroll_union :
    fromInput (fun v => whileDo (t v) (e v)) =
      choice (fun n => fromInput (fun v => unroll (t v) (e v) n)) := by
  have atVar (q : Var) (x : Row Loc) := congrFun
    (unroll_eval (t q) (e q) 1 (fun _ => x.1)) x
  funext x
  exact atVar _ x

theorem unroll_mono {i j : Nat} (p : i ≤ j) :
    Below (fromInput (fun v => unroll (t v) (e v) i))
      (fromInput (fun v => unroll (t v) (e v) j)) := by
  induction p with
  | refl => exact fun _ _ _ => id
  | @step n _ ih =>
    have atVar (q : Var) (x : Row Loc) :=
      unroll_step (t q) (e q) 1 (fun _ => x.1) n x
    exact fun x a z h => atVar _ x a z (ih x a z h)

/-- Turn a finite set of successful indices into a uniform depth. -/
theorem finite_bound (xs : List Nat) : ∃ n, ∀ i ∈ xs, i ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons i xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨i+n,fun k m => ?_⟩
    rcases List.mem_cons.mp m with rfl|u
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (h k u) (Nat.le_add_left _ _)

section Chain

variable (cs : Nat → Var → Expr Loc)
    (inc : ∀ {i j}, i ≤ j → Below (fromInput (cs i)) (fromInput (cs j)))
include inc

/-- The output test may mention any finite set of particular addresses.
Only the test needs this hypothesis, never the entire postcondition. -/
theorem uniform_hit (x : Row Loc) (q : Value Loc → HProp Loc)
    (support : Renaming.Supported (fun s => ∀ y, row q (s.onRow y) → row q y))
    (hit : ∀ a, ∃ y, choice (fun n => fromInput (cs n)) x a (some y) ∧ row q y) :
    ∃ n, ∀ a, ∃ y, fromInput (cs n) x a (some y) ∧ row q y := by
  have h (a : Allocator Loc) :
      ∃ n y, fromInput (cs n) x a (some y) ∧ row q y := by
    obtain ⟨y,⟨n,r⟩,m⟩ := hit a
    exact ⟨n,y,r,m⟩
  obtain ⟨ns,g⟩ := finite_answers x cs (fun _ => q)
    (by obtain ⟨xs,u⟩ := support; exact ⟨xs,fun s w _ => u s w⟩) h
  obtain ⟨n,k⟩ := finite_bound ns
  refine ⟨n,fun a => ?_⟩
  obtain ⟨i,m,y,z,r⟩ := g a
  exact ⟨y,inc (k i m) x a _ z,r⟩

/-- A fixed input admits a uniform index for some successful path.
This puts no bound on other paths, or on other inputs. -/
theorem uniform_chain (x : Row Loc) :
    (∀ a, ∃ y, choice (fun n => fromInput (cs n)) x a (some y)) ↔
      ∃ n, ∀ a, ∃ y, fromInput (cs n) x a (some y) := by
  constructor
  · intro u
    obtain ⟨n,h⟩ := uniform_hit cs inc x (fun _ _ => True) ⟨[],fun _ _ _ h => h⟩ (by
      intro a; obtain ⟨y,g⟩ := u a; exact ⟨y,g,trivial⟩)
    exact ⟨n,fun a => by obtain ⟨y,m,_⟩ := h a; exact ⟨y,m⟩⟩
  · rintro ⟨n,h⟩ a
    obtain ⟨y,m⟩ := h a
    exact ⟨y,n,m⟩

end Chain

/-- A fixed input admits a uniform depth for some successful path.
This puts no bound on other paths, or on other inputs. -/
theorem uniform_while (x : Row Loc) :
    (∀ a, ∃ y, fromInput (fun v => whileDo (t v) (e v)) x a (some y)) ↔
      ∃ n, ∀ a, ∃ y, fromInput (fun v => unroll (t v) (e v) n) x a (some y) := by
  rw [unroll_union]
  exact uniform_chain (fun n v => unroll (t v) (e v) n) (unroll_mono t e) x

section Contracts

variable {P Q : Ctx Loc} {c k : Comp Loc} {r : Cap Loc} {φ : Value Loc → HProp Loc}

/-- Narrowing a computation preserves safety and the upper closure of
the complete postcondition as soon as some input guarantees progress. -/
theorem upper_of_below (spec : Triple P c Q) (le : Below k c)
    (live : ∀ ⦃s⦄, P s → ∃ x, s.has x ∧ ∀ a, ∃ y, k x a (some y)) :
    Triple P k (Upper Q) := by
  rintro X ⟨s,h,p⟩
  obtain ⟨u,g,q⟩ := spec.run h p
  obtain ⟨x,m,f⟩ := live p
  obtain ⟨a,e⟩ := origin h m
  obtain ⟨y,w⟩ := f a
  let v : Cap Loc := ⟨fun z => observe (extend k X) (some z),y,a,step.mpr ⟨x,e,w⟩⟩
  refine ⟨v,⟨safe_extend h ?_,fun _ => Iff.rfl⟩,u,?_,q⟩
  · exact fun _ _ l bad => step_safe g l (le _ _ _ bad)
  · rintro z ⟨b,l⟩
    obtain ⟨i,o,d⟩ := step.mp l
    exact (exit_iff g z).mpr ⟨b,i,o,le _ _ _ d⟩

private theorem productive (spec : Triple P c Q) (p : P r) :
    ∃ x, r.has x ∧ ∀ a, ∃ y, c x a (some y) := by
  have m : Q ⊢ᶜ Lower (Upper (Atom fun _ _ => True)) := by
    intro s _
    obtain ⟨y,h⟩ := s.live
    exact lower_upper_atom.mpr ⟨_,h,trivial⟩
  obtain ⟨x,h,k⟩ := spec.forces m p
  refine ⟨x,h,fun a => ?_⟩
  obtain ⟨y,w,_⟩ := k a
  exact ⟨y,w⟩

private theorem includes {s : Cap Loc} (h : Lower (Atom (Function.curry r.has)) s) :
    r ≤ s := by
  obtain ⟨u,m,p⟩ := h
  rw [atom_has] at p
  exact p ▸ m

/-- Keep finitely many branches for this actual input group, even if
it has infinitely many rows. The same branches suffice on larger groups
satisfying the original precondition. -/
theorem finite_choice (ks : I → Var → Expr Loc)
    (spec : Triple P (choice fun i => fromInput (ks i)) Q) (p : P r) :
    ∃ js : List I, js ≠ [] ∧ Triple (Both P (Lower (Atom (Function.curry r.has))))
      (choice fun i : {i // i ∈ js} => fromInput (ks i.val)) (Upper Q) := by
  obtain ⟨x,m,g⟩ := productive spec p
  have h (a : Allocator Loc) : ∃ i y, fromInput (ks i) x a (some y) := by
    obtain ⟨y,i,t⟩ := g a
    exact ⟨i,y,t⟩
  obtain ⟨js,f⟩ := finite_progress x ks h
  refine ⟨js,?_,upper_of_below (spec.strengthen (fun _ e => e.1)) ?_ ?_⟩
  · obtain ⟨i,u,_⟩ := f .allFree
    rintro rfl; contradiction
  · rintro _ _ _ ⟨i,u⟩
    exact ⟨i.val,u⟩
  · intro s u
    refine ⟨x,includes u.2 m,fun a => ?_⟩
    obtain ⟨i,l,y,w⟩ := f a
    exact ⟨y,⟨i,l⟩,w⟩

section Chain

variable (cs : Nat → Var → Expr Loc)
    (inc : ∀ {i j}, i ≤ j → Below (fromInput (cs i)) (fromInput (cs j)))
include inc

theorem chain_group
    (spec : Triple P (choice (fun n => fromInput (cs n))) Q) (p : P r) :
    ∃ n, Triple (Both P (Lower (Atom (Function.curry r.has))))
      (fromInput (cs n)) (Upper Q) := by
  obtain ⟨x,m,h⟩ := productive spec p
  obtain ⟨n,g⟩ := (uniform_chain cs inc x).mp h
  refine ⟨n,upper_of_below (spec.strengthen fun _ q => q.1) ?_ ?_⟩
  · exact fun _ _ _ u => ⟨n,u⟩
  · exact fun _ q => ⟨x,includes q.2 m,g⟩

/-- No bound on group size is needed. The exact input pins down one
group, so the depth is chosen outside the public triple. -/
theorem chain_atom
    (spec : Triple (Atom φ) (choice (fun n => fromInput (cs n))) Q) :
    ∃ n, Triple (Atom φ) (fromInput (cs n)) (Upper Q) := by
  by_cases sat : ∃ r, Atom φ r
  · obtain ⟨r,p⟩ := sat
    obtain ⟨n,w⟩ := chain_group cs inc spec p
    refine ⟨n,w.strengthen ?_⟩
    intro s q
    exact ⟨q,s,Group.incl_refl _,fun x => (q x).trans (p x).symm⟩
  · exact ⟨0,by rintro _ ⟨r,_,h⟩; exact (sat ⟨r,h⟩).elim⟩

/-- Preserve finitely many required hits simultaneously. Different tests
may use different productive rows of the same exact input group. -/
theorem chain_hits
    (spec : Triple (Atom φ) (choice (fun n => fromInput (cs n))) Q)
    (tests : List (Value Loc → HProp Loc))
    (support : ∀ q ∈ tests, Renaming.Supported (fun s => ∀ y, row q (s.onRow y) → row q y))
    (need : ∀ q ∈ tests, Q ⊢ᶜ Lower (Upper (Atom q))) :
    ∃ n, Triple (Atom φ) (fromInput (cs n))
      (Both (Upper Q) (fun s => ∀ q ∈ tests, Lower (Upper (Atom q)) s)) := by
  by_cases sat : ∃ r, Atom φ r
  · obtain ⟨r,p⟩ := sat
    obtain ⟨x,m,h⟩ := productive spec p
    obtain ⟨b,first⟩ := (uniform_chain cs inc x).mp h
    have uniform : ∃ n, ∀ q ∈ tests, ∃ y, r.has y ∧
        ∀ a, ∃ z, fromInput (cs n) y a (some z) ∧ row q z := by
      induction tests with
      | nil => exact ⟨0,by simp⟩
      | cons q qs ih =>
        obtain ⟨n,l⟩ := ih (fun u g => support u (List.mem_cons_of_mem _ g))
          (fun u g => need u (List.mem_cons_of_mem _ g))
        obtain ⟨y,w,f⟩ := spec.forces (need q (by simp)) p
        obtain ⟨i,k⟩ := uniform_hit cs inc y q (support q (by simp)) f
        refine ⟨n+i,fun u g => ?_⟩
        rcases List.mem_cons.mp g with rfl | g
        · refine ⟨y,w,fun a => ?_⟩
          obtain ⟨z,u,v⟩ := k a
          exact ⟨z,inc (Nat.le_add_left i n) _ _ _ u,v⟩
        · obtain ⟨y,w,f⟩ := l u g
          refine ⟨y,w,fun a => ?_⟩
          obtain ⟨z,u,v⟩ := f a
          exact ⟨z,inc (Nat.le_add_right n i) _ _ _ u,v⟩
    obtain ⟨n,u⟩ := uniform
    have core : Triple (Atom φ) (fromInput (cs (b+n))) (Upper Q) := by
      apply upper_of_below spec
      · exact fun _ _ _ g => ⟨b+n,g⟩
      · intro s g
        refine ⟨x,(g x).mpr ((p x).mp m),fun a => ?_⟩
        obtain ⟨y,w⟩ := first a
        exact ⟨y,inc (Nat.le_add_right b n) _ _ _ w⟩
    refine ⟨b+n,?_⟩
    rintro X ⟨s,h,g⟩
    obtain ⟨out,o,j⟩ := core.run h g
    refine ⟨out,o,j,fun q l => ?_⟩
    obtain ⟨y,hy,f⟩ := u q l
    obtain ⟨a,w⟩ := origin h ((g y).mpr ((p y).mp hy))
    obtain ⟨z,d,k⟩ := f a
    exact lower_upper_atom.mpr ⟨z,(exit_iff o _).mpr
      ⟨a,y,w,inc (Nat.le_add_left n b) _ _ _ d⟩,k⟩
  · exact ⟨0,by rintro _ ⟨r,_,p⟩; exact (sat ⟨r,p⟩).elim⟩

/-- A finite exact output can be preserved in full, without assuming
finite input, deterministic execution, or a separate bound on time. -/
theorem chain_exact {ψ : Value Loc → HProp Loc}
    (spec : Triple (Atom φ) (choice (fun n => fromInput (cs n))) (Atom ψ))
    (ys : List (Row Loc)) (finite : ∀ y, row ψ y ↔ y ∈ ys) :
    ∃ n, Triple (Atom φ) (fromInput (cs n)) (Atom ψ) := by
  let singleton := fun y : Row Loc => fun v h => (v,h) = y
  have need : ∀ q ∈ ys.map singleton, Atom ψ ⊢ᶜ Lower (Upper (Atom q)) := by
    intro q h s p
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
    exact lower_upper_atom.mpr ⟨y,(p y).mpr ((finite y).mpr m),rfl⟩
  have support : ∀ q ∈ ys.map singleton,
      Renaming.Supported (fun s => ∀ y, row q (s.onRow y) → row q y) := by
    intro q h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨xs,g⟩ := Renaming.Supported.inputRow y
    refine ⟨xs,fun s m z u => ?_⟩
    change s.onRow z = y at u
    exact (s.row_row z).symm.trans ((congrArg s.onRow u).trans (g s m))
  obtain ⟨n,k⟩ := chain_hits cs inc spec _ support need
  refine ⟨n,k.weaken ?_⟩
  intro r h y
  refine ⟨fun u => upper_atom.mp h.1 u,fun u => ?_⟩
  obtain ⟨z,m,d⟩ := lower_upper_atom.mp (h.2 (singleton y)
    (List.mem_map.mpr ⟨y,(finite y).mp u,rfl⟩))
  change z = y at d
  exact d ▸ m

end Chain

end Contracts

end
end CSL.HeapLang
