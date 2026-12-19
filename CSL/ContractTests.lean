import CSL.Bind
import CSL.Contracts
import CSL.Reserve

/-! Ordinary one-call contracts. What can be learned by testing two
visible inputs at a time, with implications between reachability claims?
We use full semantic row predicates throughout. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P R : Ctx Loc} {f g : Comp Loc}

/-- A group satisfies all reachability implications of P exactly when
it can be covered by P groups. To separate it, choose a row in the
group and look for a forced exit outside the group. -/
theorem fusion_iff_implications {s : Cap Loc} :
    Fusion P s ↔ ∀ φ ψ : Value Loc → HProp Loc,
      (P ⊢ᶜ fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r) →
      Lower (Upper (Atom φ)) s → Lower (Upper (Atom ψ)) s := by
  constructor
  · intro u φ ψ h t
    obtain ⟨r,sub,p,q⟩ := fusion_iff_tests.mp u φ t
    obtain ⟨y,m,e⟩ := lower_upper_atom.mp (h p q)
    exact lower_upper_atom.mpr ⟨y,sub m,e⟩
  · intro all
    apply fusion_iff_tests.mpr
    intro φ t
    apply Classical.byContradiction
    intro bad
    have imp : P ⊢ᶜ fun r => Lower (Upper (Atom φ)) r →
        Lower (Upper (Atom fun v h => ¬ s.has (v,h))) r := by
      intro r p hit
      apply Classical.byContradiction
      intro miss
      apply bad
      refine ⟨r,?_,p,hit⟩
      intro y m
      exact Classical.byContradiction fun no => miss (lower_upper_atom.mpr ⟨y,m,no⟩)
    obtain ⟨y,m,e⟩ := lower_upper_atom.mp (all φ _ imp t)
    exact e m

/-- Without closure on the precondition, tests transfer arbitrary
postconditions up to fusion. This also covers unsatisfiable inputs. -/
theorem transfer_iff_fusion :
    (∀ φ ψ : Value Loc → HProp Loc,
      Triple P f (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r) →
      Triple R g (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r)) ↔
    ∀ Q, Triple P f Q → Triple R g (Fusion Q) := by
  constructor
  · intro tests Q spec X pre
    have valid := tests (fun _ => emp) (fun _ => emp) (spec.weaken (fun _ _ h => h))
    obtain ⟨s,hs,_⟩ := valid X pre
    refine ⟨s,hs,fusion_iff_implications.mpr ?_⟩
    intro φ ψ h
    exact (sat_iff hs _).mp (tests φ ψ (spec.weaken h) X pre)
  · intro h φ ψ t
    exact (h _ t).weaken fun _ m => fusion_iff_implications.mp m φ ψ (fun _ u => u)

/-- Union-closed input assertions have union-closed families of
reachable outputs. Merge the real input indexings, including overlaps. -/
theorem reach_fusion (close : Fusion P ⊢ᶜ P) :
    Fusion (Reach P f) ⊢ᶜ Reach P f := by
  rintro s ⟨I,ne,m⟩
  letI : Nonempty I := ne
  obtain ⟨X,⟨r,h,p⟩,e⟩ := sumOf_reach (A := fun _ : I => P) (g := f) m
  exact ⟨X,⟨r,h,close ⟨I,ne,p⟩⟩,e⟩

/-- For an exact input or, more generally, a union-closed precondition,
implications between reachability claims transfer every postcondition. -/
theorem transfer_iff_implications (close : Fusion P ⊢ᶜ P) :
    (∀ Q, Triple P f Q → Triple R g Q) ↔
    (∀ φ ψ : Value Loc → HProp Loc,
      Triple P f (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r) →
      Triple R g (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r)) := by
  constructor
  · exact fun h _ _ => h _
  · intro tests Q t
    have keep : Triple P f (Reach P f) := by
      intro X m
      obtain ⟨s,h,_⟩ := t X m
      exact ⟨s,h,X,m,h⟩
    exact ((transfer_iff_fusion.mp tests _ keep).weaken
      (reach_fusion close)).weaken (reach_le t)

/-- The order of contracts is preserved if every replacement outcome
on a safe row is a nonempty union of original outcomes on that row.
The union can be empty in results, but then at least one real policy
must account for the silence. If no row ensures progress, there is no
valid contract with a satisfiable precondition. -/
theorem transfer_of_unions
    (cover : (∃ u, ∀ a, ¬ f u a none ∧ ∃ y, f u a (some y)) →
      ∀ x, (∀ a, ¬ f x a none) → ∀ b,
        ∃ A : Group (Allocator Loc), ∀ z, g x b z ↔ ∃ a, A.has a ∧ f x a z)
    (P Q : Ctx Loc) (t : Triple P f Q) : Triple P g Q := by
  rintro X ⟨r,h,p⟩
  obtain ⟨_,hs,_⟩ := t.run (spread_sees r) p
  have safe (x) (m : r.has x) (a) : ¬ f x a none :=
    step_safe hs (x := x) (a := a) ⟨_,m,rfl⟩
  have always : Q ⊢ᶜ Lower (Upper (Atom fun _ _ => True)) := by
    intro s _
    obtain ⟨y,m⟩ := s.live
    exact lower_upper_atom.mpr ⟨_,m,trivial⟩
  obtain ⟨u,m,live⟩ := t.forces always p
  have start : ∃ u, ∀ a, ¬ f u a none ∧ ∃ y, f u a (some y) := by
    refine ⟨u,fun a => ⟨safe u m a,?_⟩⟩
    obtain ⟨y,l,_⟩ := live a
    exact ⟨_,l⟩
  have sub {x b} (hit : X b (some x)) :
      ∃ A : Group (Allocator Loc), ∀ z, g x b z ↔ ∃ a, A.has a ∧ f x a z :=
    cover start x (safe x (seen h hit)) b
  let Y : Collect Loc := fun a z => ∃ b x, X b (some x) ∧ z = some x ∧ ∀ t, f x a t → g x b t
  have hy : Sees Y r := by
    constructor
    · rintro ⟨_,_,_,_,e,_⟩; contradiction
    · intro x; constructor
      · rintro ⟨_,_,y,m,e,_⟩; cases Option.some.inj e; exact seen h m
      · intro m
        obtain ⟨b,u⟩ := origin h m
        obtain ⟨A,e⟩ := sub u
        obtain ⟨a,v⟩ := A.live
        exact ⟨a,b,x,u,rfl,fun z fz => (e z).mpr ⟨a,v,fz⟩⟩
  obtain ⟨s,run,q⟩ := t.run hy p
  refine ⟨s,sees_extend h ?_ ?_,q⟩
  · intro b x m bad
    obtain ⟨A,e⟩ := sub m
    obtain ⟨a,_,v⟩ := (e none).mp bad
    exact safe x (seen h m) a v
  · intro y
    rw [exit_iff run]
    constructor
    · rintro ⟨a,x,⟨b,i,u,e,l⟩,w⟩
      cases Option.some.inj e
      exact ⟨b,_,u,l _ w⟩
    · rintro ⟨b,x,m,w⟩
      obtain ⟨A,e⟩ := sub m
      obtain ⟨a,v,o⟩ := (e _).mp w
      exact ⟨a,x,⟨b,x,m,rfl,fun z t => (e z).mpr ⟨a,v,t⟩⟩,o⟩

namespace HeapLang

/-- Give the row under test and a guaranteed productive row different
contents at the reserved cell. This prevents any output of the second
row from concealing either a missing or an extra output of the first. -/
private theorem unions_of_two (p : Loc) (e : Var → Expr Loc) :
    ∃ u : Row Loc, u.2.get p = some (.bool true) ∧
      ∀ k : Var → Expr Loc, (∀ x : Row Loc, x.2.get p = some (.bool false) →
        ∀ Q, Triple (Plus (AtRow x) (AtRow u)) (fromInput e) Q →
          Triple (Plus (AtRow x) (AtRow u)) (fromInput k) Q) →
      (∃ v, ∀ a, ¬ fromInput e v a none ∧ ∃ y, fromInput e v a (some y)) →
      ∀ x, (∀ a, ¬ fromInput e x a none) → ∀ b, ∃ A : Group (Allocator Loc), ∀ z,
        fromInput k x b z ↔ ∃ a, A.has a ∧ fromInput e x a z := by
  by_cases start : ∃ u, ∀ a, ¬ fromInput e u a none ∧ ∃ y, fromInput e u a (some y)
  case neg => exact ⟨(.unit,Heap.cell p (.bool true)),Heap.get_cell ..,fun _ _ h => (start h).elim⟩
  obtain ⟨u,live⟩ := start
  obtain ⟨pack,atCell,inj,fault,push,pull⟩ := reserve_cell p
  let L := pack (.bool false)
  let H := pack (.bool true)
  refine ⟨H u,atCell _ _,?_⟩
  intro k test _ x safe b
  have apart (v w) : L v ≠ H w := by
    intro eq
    have h : some (Value.bool (Loc := Loc) false) = some (.bool true) := by
      rw [← atCell (.bool false) v,show pack (.bool false) v = H w from eq]
      exact atCell _ _
    cases h
  let r := (Group.one (L x)).union (Group.one (H u))
  let P := Atom (Function.curry r.has)
  have pr : P r := atom_has.mpr rfl
  have source : Triple P (fromInput e) (Reach P (fromInput e)) := by
    rintro X ⟨s,h,q⟩
    have eq := atom_has.mp q; subst s
    obtain ⟨d,hd⟩ := origin h (x := H u) (.inr rfl)
    obtain ⟨a,l⟩ := pull d (.bool true)
    obtain ⟨z,m⟩ := (live a).2
    have out : observe (extend (fromInput e) X) (some (H z)) :=
      ⟨d,step.mpr ⟨_,hd,(l e u (live a).1 _).mpr ⟨z,m,rfl⟩⟩⟩
    let y : Cap Loc := ⟨fun w => observe (extend (fromInput e) X) (some w),_,out⟩
    have run : Sees (extend (fromInput e) X) y := by
      refine ⟨safe_extend h ?_,fun _ => Iff.rfl⟩
      intro c v hv bad
      rcases seen h hv with rfl | rfl
      · obtain ⟨a,l⟩ := pull c (.bool false)
        obtain ⟨_,_,no⟩ := (l e x (safe a) _).mp bad
        contradiction
      · obtain ⟨a,l⟩ := pull c (.bool true)
        obtain ⟨_,_,no⟩ := (l e u (live a).1 _).mp bad
        contradiction
    exact ⟨y,run,X,⟨r,h,pr⟩,run⟩
  have transfer := test (L x) (atCell _ _)
  rw [plus_rows] at transfer
  have target : Triple P (fromInput k) (Reach P (fromInput e)) := transfer _ source
  obtain ⟨_,broad,_⟩ := target.run (spread_sees r) pr
  have kx : ¬ fromInput k x b none := fun bad =>
    step_safe broad (a := .allFree) (x := L x) ⟨_,.inl rfl,rfl⟩ (fault k x b _ bad)
  have ku : ¬ fromInput k u b none := fun bad =>
    step_safe broad (a := .allFree) (x := H u) ⟨_,.inr rfl,rfl⟩ (fault k u b _ bad)
  obtain ⟨d,direct⟩ := push b
  obtain ⟨s,actual,Y,⟨t,hy,m⟩,old⟩ := target.run (fixed_sees d r) pr
  have eq := atom_has.mp m; subst t
  have left (y) : s.has (L y) ↔ fromInput k x b (some y) := by
    rw [fixed_exit actual]
    constructor
    · rintro ⟨v,(rfl|rfl),o⟩
      · obtain ⟨w,a,z⟩ := (direct _ k x kx _).mp o
        cases inj _ _ _ (Option.some.inj z)
        exact a
      · obtain ⟨w,_,z⟩ := (direct _ k u ku _).mp o
        exact (apart y w (Option.some.inj z)).elim
    · exact fun h => ⟨_,.inl rfl,(direct _ k x kx _).mpr ⟨_,h,rfl⟩⟩
  let A := fun a => ∃ c, Y c (some (L x)) ∧ ∀ z, fromInput e (L x) c z ↔
    ∃ w, fromInput e x a (some w) ∧ z = some (L w)
  have nonempty : ∃ a, A a := by
    obtain ⟨c,o⟩ := origin hy (x := L x) (.inl rfl)
    obtain ⟨a,l⟩ := pull c (.bool false)
    exact ⟨a,c,o,l e x (safe a)⟩
  refine ⟨⟨A,nonempty⟩,?_⟩
  intro z
  cases z with
  | none =>
    exact ⟨fun m => (kx m).elim,by rintro ⟨a,_,m⟩; exact (safe a m).elim⟩
  | some y =>
    rw [← left,exit_iff old]
    constructor
    · rintro ⟨c,v,h,o⟩
      rcases seen hy h with rfl | rfl
      · obtain ⟨a,l⟩ := pull c (.bool false)
        obtain ⟨w,f,z⟩ := (l e x (safe a) _).mp o
        cases inj _ _ _ (Option.some.inj z)
        exact ⟨a,⟨c,h,l e x (safe a)⟩,f⟩
      · obtain ⟨a,l⟩ := pull c (.bool true)
        obtain ⟨w,_,z⟩ := (l e u (live a).1 _).mp o
        exact (apart y w (Option.some.inj z)).elim
    · rintro ⟨a,⟨c,h,l⟩,f⟩
      exact ⟨c,_,h,(l _).mpr ⟨y,f,rfl⟩⟩

/-- One-call contract inclusion for public expressions has a local
description even when a safe input may have no normal return. -/
theorem theory_iff_unions (e k : Var → Expr Loc) :
    (∀ P Q, Triple P (fromInput e) Q → Triple P (fromInput k) Q) ↔
      ((∃ u, ∀ a, ¬ fromInput e u a none ∧ ∃ y, fromInput e u a (some y)) →
        ∀ x, (∀ a, ¬ fromInput e x a none) → ∀ b,
          ∃ A : Group (Allocator Loc), ∀ z,
            fromInput k x b z ↔ ∃ a, A.has a ∧ fromInput e x a z) := by
  constructor
  · intro h
    obtain ⟨p,_⟩ := InfiniteLoc.fresh (Loc := Loc) []
    obtain ⟨_,_,transfer⟩ := unions_of_two p e
    exact transfer k (fun _ _ => h _)
  · exact transfer_of_unions

/-- Choose one row once for the original library. All tests pair it
with a single other row. The designated cell contains opposite bits.
The fixed row works for every proposed replacement and every test. -/
theorem theory_iff_two_inputs (p : Loc) (e : Var → Expr Loc) :
    ∃ u : Row Loc, u.2.get p = some (.bool true) ∧
      ∀ k : Var → Expr Loc,
      (∀ P Q, Triple P (fromInput e) Q → Triple P (fromInput k) Q) ↔
      ∀ x : Row Loc, x.2.get p = some (.bool false) → ∀ φ ψ : Value Loc → HProp Loc,
        Triple (Plus (AtRow x) (AtRow u)) (fromInput e)
          (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r) →
        Triple (Plus (AtRow x) (AtRow u)) (fromInput k)
          (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r) := by
  obtain ⟨u,h,transfer⟩ := unions_of_two p e
  refine ⟨u,h,fun k => ⟨fun inc _ _ _ _ => inc _ _,?_⟩⟩
  intro tests
  apply transfer_of_unions
  apply transfer k
  intro x m
  have close : Fusion (Plus (AtRow x) (AtRow u)) ⊢ᶜ Plus (AtRow x) (AtRow u) := by
    rw [plus_rows,fusion_atom]
    exact fun _ h => h
  exact (transfer_iff_implications close).mpr (tests x m)

end HeapLang

end
end CSL
