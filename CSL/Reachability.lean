import CSL.BoundsCut

/-! A public outcome is possible exactly when the runs compatible
with it cover both endpoints. The set of allowed runs is used only
for testing public contracts. It never replaces a real input to bind. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {Q : Ctx Loc} {g : Comp Loc}
    {r s : Cap Loc} {x : Row Loc}

/-- A silent run can cover an input but cannot supply an output.
A run with a fault cannot be used, even if it has useful replies.
The same input may contribute at multiple policies. -/
theorem reach_iff_cover :
    let allowed := fun x a => ¬ g x a none ∧ ∀ y, g x a (some y) → s.has y
    Reach (Atom (Function.curry r.has)) g s ↔
      (∀ x, r.has x → ∃ a, allowed x a) ∧
      (∀ y, s.has y → ∃ x a, r.has x ∧ allowed x a ∧ g x a (some y)) := by
  intro allowed
  constructor
  · rintro ⟨X,⟨u,h,m⟩,e⟩
    rw [atom_has] at m; subst u
    have good {x a} (p : X a (some x)) : allowed x a :=
      ⟨step_safe e p,fun y q => (exit_iff e _).mpr ⟨a,x,p,q⟩⟩
    constructor
    · intro x k
      obtain ⟨a,p⟩ := origin h k
      exact ⟨a,good p⟩
    · intro y k
      obtain ⟨a,x,p,q⟩ := (exit_iff e y).mp k
      exact ⟨x,a,seen h p,good p,q⟩
  · rintro ⟨first,last⟩
    obtain ⟨X,h,e⟩ := collect_rows first
    refine ⟨X,⟨_,h,atom_has.mpr rfl⟩,sees_extend h ?_ ?_⟩
    · exact fun a x p => ((e a x).mp p).2.1
    · intro y
      constructor
      · intro m
        obtain ⟨x,a,p,u,t⟩ := last y m
        exact ⟨a,x,(e a x).mpr ⟨p,u⟩,t⟩
      · rintro ⟨a,x,p,t⟩; exact ((e a x).mp p).2.2 y t

/-- A validity obligation and exclusion of each forbidden group suffice. -/
theorem wp_by_exclusion :
    wp g Q r ↔ wp g (fun _ => True) r ∧
      ∀ s, ¬ Q s → ¬ Reach (Atom (Function.curry r.has)) g s := by
  rw [wp,triple_iff_reach]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · exact fun t _ n p => n (t p)
  · exact fun h s p => Classical.byContradiction fun n => h s n p

/-- The real reply sits in the second field. The unit alternative
cannot make a test on these replies true. -/
theorem Bind.fallback_hit_iff {a : Allocator Loc} (m : Represents (Bind.withFallback g x a) s)
    (W : Value Loc → HProp Loc) :
    Lower (Upper (Atom fun p h => ∃ v, p = .pair .unit v ∧ W v h)) s ↔
      ∃ y, g x a (some y) ∧ row W y := by
  rw [lower_upper_atom]
  constructor
  · rintro ⟨⟨p,h⟩,e,v,t,u⟩
    change p = .pair .unit v at t
    subst p
    rcases (Bind.fallback_eval ..).mp ((m.mem _).mpr e) with bad|⟨bad,_⟩|⟨⟨w,l⟩,k,d⟩
    · cases bad
    · cases bad
    · cases d; exact ⟨_,k,u⟩
  · rintro ⟨⟨v,h⟩,e,w⟩
    exact ⟨(.pair .unit v,h),(m.mem _).mp
      ((Bind.fallback_eval ..).mpr (.inr (.inr ⟨_,e,rfl⟩))),v,rfl,w⟩

/-- Test the implication using only an ordinary triple, even on
a completely silent row. Multiple replies at one policy stay together. -/
theorem Bind.fallback_implication_iff (A B : Value Loc → HProp Loc) :
    Triple (AtRow x) (Bind.withFallback g) (fun s =>
      Lower (Upper (Atom fun p h => ∃ v, p = .pair .unit v ∧ A v h)) s →
      Lower (Upper (Atom fun p h => ∃ v, p = .pair .unit v ∧ B v h)) s) ↔
    ∀ a, ¬ g x a none ∧ ((∃ y, g x a (some y) ∧ row A y) →
      ∃ y, g x a (some y) ∧ row B y) := by
  constructor
  · intro t a
    obtain ⟨s,h,u⟩ := t.test a x (fun _ => Iff.rfl)
    rw [Bind.fallback_hit_iff h,Bind.fallback_hit_iff h] at u
    exact ⟨fun bad => h.safe ((Bind.fallback_eval ..).mpr (.inr (.inl ⟨rfl,bad⟩))),u⟩
  · intro e
    rw [← upper_atRow]
    apply (triple_from_upper_iff ?_).mpr
    · intro y hy a
      have m : y = x := hy
      subst y
      let s : Cap Loc := ⟨fun w => Bind.withFallback g x a (some w),
        _,(Bind.fallback_eval ..).mpr (.inl rfl)⟩
      have h : Represents (Bind.withFallback g x a) s := by
        refine ⟨?_,fun _ => Iff.rfl⟩
        intro bad
        rcases (Bind.fallback_eval ..).mp bad with f|⟨_,t⟩|⟨_,_,f⟩
        · cases f
        · exact (e a).1 t
        · cases f
      refine ⟨s,h,?_⟩
      exact fun hit => (Bind.fallback_hit_iff h B).mpr ((e a).2 ((Bind.fallback_hit_iff h A).mp hit))
    · rintro r ⟨J,ne,m,rfl,u⟩ hit
      obtain ⟨x,⟨j,w⟩,q⟩ := lower_upper_atom.mp hit
      obtain ⟨y,h,b⟩ := lower_upper_atom.mp (u j (lower_upper_atom.mpr ⟨x,w,q⟩))
      exact lower_upper_atom.mpr ⟨y,⟨j,h⟩,b⟩

/-- Transform a joint implication without opening the policy in a
contract. A source test in the antecedent fails exactly when one run
can supply its requested witness while avoiding the conclusion.
The separate validity obligation also accounts for total silence. -/
theorem wp_implication (g : Comp Loc) (A : I → Value Loc → HProp Loc)
    (B : Value Loc → HProp Loc) (r : Cap Loc) :
    let enc := fun (W : Value Loc → HProp Loc) p h => ∃ v, p = Value.pair .unit v ∧ W v h
    let D := fun v h => Triple (AtRow (v,h)) g (Lower (Upper (Atom B)))
    let E := fun i v h => Triple (AtRow (v,h)) (Bind.withFallback g) (fun t =>
      Lower (Upper (Atom (enc (A i)))) t → Lower (Upper (Atom (enc B))) t)
    wp g (fun s => (∀ i, Lower (Upper (Atom (A i))) s) → Lower (Upper (Atom B)) s) r ↔
      wp g (fun _ => True) r ∧
        ((∀ i, Lower (Upper (Atom fun v h => ¬ E i v h)) r) → Lower (Upper (Atom D)) r) := by
  intro enc D E
  have d (x : Row Loc) : row D x ↔ ∀ a, ¬ g x a none ∧ ∃ y, g x a (some y) ∧ row B y :=
    hit_at_row
  have e (i : I) (x : Row Loc) : row (E i) x ↔
      ∀ a, ¬ g x a none ∧ ((∃ y, g x a (some y) ∧ row (A i) y) →
        ∃ y, g x a (some y) ∧ row B y) := Bind.fallback_implication_iff (A i) B
  have safe (ok : wp g (fun _ => True) r) {x} (m : r.has x) (a) : ¬ g x a none := by
    obtain ⟨_,out,_⟩ := wp_iff.mp ok _ (spread_sees r)
    exact step_safe out (x := x) (a := a) ⟨x,m,rfl⟩
  constructor
  · intro t
    have live : wp g (fun _ => True) r := Triple.weaken t (fun _ _ => trivial)
    refine ⟨live,?_⟩
    intro hits
    apply Classical.byContradiction; intro miss
    let avoid (x : Row Loc) (a : Allocator Loc) := ¬ ∃ y, g x a (some y) ∧ row B y
    have cover : ∀ x, r.has x → ∃ a, avoid x a := by
      intro x u
      apply Classical.byContradiction; intro bad
      apply miss
      exact lower_upper_atom.mpr ⟨x,u,(d x).mpr (fun a =>
        ⟨safe live u a,Classical.byContradiction fun v => bad ⟨a,v⟩⟩)⟩
    obtain ⟨X,h,c⟩ := collect_rows cover
    obtain ⟨s,k,imp⟩ := wp_iff.mp t _ h
    have all (i : I) : Lower (Upper (Atom (A i))) s := by
      obtain ⟨x,m,notE⟩ := lower_upper_atom.mp (hits i)
      apply Classical.byContradiction; intro bad
      apply notE
      apply (e i x).mpr
      intro a
      refine ⟨safe live m a,?_⟩
      rintro ⟨y,u,w⟩
      apply Classical.byContradiction; intro fail
      exact bad (lower_upper_atom.mpr
        ⟨y,(exit_iff k _).mpr ⟨a,x,(c a x).mpr ⟨m,fail⟩,u⟩,w⟩)
    obtain ⟨y,u,b⟩ := lower_upper_atom.mp (imp all)
    obtain ⟨a,x,m,z⟩ := (exit_iff k y).mp u
    exact ((c a x).mp m).2 ⟨y,z,b⟩
  · rintro ⟨ok,imp⟩
    apply wp_iff.mpr
    intro X h
    obtain ⟨s,k,_⟩ := wp_iff.mp ok _ h
    refine ⟨s,k,?_⟩
    intro hits
    apply Classical.byContradiction; intro no
    have miss {a x} (m : X a (some x)) : ¬ ∃ y, g x a (some y) ∧ row B y := by
      rintro ⟨y,u,b⟩
      exact no (lower_upper_atom.mpr ⟨y,(exit_iff k _).mpr ⟨a,x,m,u⟩,b⟩)
    have prem (i) : Lower (Upper (Atom fun v l => ¬ E i v l)) r := by
      obtain ⟨y,m,u⟩ := lower_upper_atom.mp (hits i)
      obtain ⟨a,x,z,b⟩ := (exit_iff k _).mp m
      exact lower_upper_atom.mpr ⟨x,seen h z,fun good => miss z (((e i x).mp good a).2 ⟨y,b,u⟩)⟩
    obtain ⟨x,m,u⟩ := lower_upper_atom.mp (imp prem)
    obtain ⟨a,l⟩ := origin h m
    exact miss l (((d x).mp u a).2)

/-- At a single input the extra alternative makes a validity test
exactly a safety test. -/
theorem Bind.fallback_valid :
    Triple (AtRow x) (Bind.withFallback g) (fun _ => True) ↔ ∀ a, ¬ g x a none := by
  simpa only [imp_self, and_true] using
    (Bind.fallback_implication_iff (x := x) (g := g) (fun _ => emp) (fun _ => emp))

/-- Decompose validity into safety on every row and one source of
progress working for every policy. Other rows can be silent. -/
theorem wp_validity (g : Comp Loc) :
    wp g (fun _ => True) =
    Both (Upper (Atom fun v h => Triple (AtRow (v,h)) (Bind.withFallback g) (fun _ => True)))
      (Lower (Upper (Atom fun v h => Triple (AtRow (v,h)) g (fun _ => True)))) := by
  funext r; apply propext
  have any : (fun _ => True) ⊢ᶜ Lower (Upper (Atom (Loc := Loc) fun _ _ => True)) := by
    intro s _
    obtain ⟨y,h⟩ := s.live
    exact lower_upper_atom.mpr ⟨y,h,trivial⟩
  constructor
  · intro t
    obtain ⟨s,k,_⟩ := wp_iff.mp t _ (spread_sees _)
    have safe (x) (m : r.has x) (a) : ¬ g x a none :=
      step_safe k (x := x) (a := a) ⟨x,m,rfl⟩
    obtain ⟨x,p,h⟩ := Triple.forces t any (atom_has.mpr rfl)
    have out : Triple (AtRow x) g (Lower (Upper (Atom fun _ _ => True))) :=
      hit_at_row.mpr (fun a => ⟨safe x p a,h a⟩)
    exact ⟨upper_atom.mpr (fun x m => Bind.fallback_valid.mpr (safe x m)),
      lower_upper_atom.mpr ⟨x,p,out.weaken (fun _ _ => trivial)⟩⟩
  · rintro ⟨u,h⟩
    apply wp_iff.mpr
    intro X m
    obtain ⟨x,p,k⟩ := lower_upper_atom.mp h
    have t : Triple (AtRow x) g (fun _ => True) := k
    obtain ⟨a,e⟩ := origin m p
    obtain ⟨y,w⟩ := t.progress a (fun _ => Iff.rfl)
    have live : ∃ y, observe (extend g X) (some y) := ⟨y,a,step.mpr ⟨x,e,w⟩⟩
    refine ⟨⟨_,live⟩,⟨safe_extend m ?_,fun _ => Iff.rfl⟩,trivial⟩
    exact fun b z i => Bind.fallback_valid.mp (upper_atom.mp u (seen m i)) b

/-- This also covers the empty conjunction, for which validity is
the entire obligation. -/
theorem wp_allOf (g : Comp Loc) (Q : I → Ctx Loc) :
    wp g (AllOf Q) = Both (wp g (fun _ => True)) (AllOf fun i => wp g (Q i)) := by
  funext r; apply propext
  constructor
  · intro t
    exact ⟨Triple.weaken t (fun _ _ => trivial), fun i => Triple.weaken t (fun _ p => p i)⟩
  · rintro ⟨t,m⟩
    apply wp_iff.mpr
    intro X h
    obtain ⟨s,u,_⟩ := wp_iff.mp t X h
    exact ⟨s,u,fun i => (sat_iff u _).mp (wp_iff.mp (m i) X h)⟩

end
end CSL
