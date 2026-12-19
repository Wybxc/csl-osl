import CSL.ContractTests
import CSL.BindCases
import CSL.Requery
import CSL.Intervals

/-! Sharpness checks for testing ordinary contracts. Silent rows need a
companion. Fixed preconditions need care when they exclude unions. Two
pointer experiments separate joint claims from individual bounds. -/
namespace CSL
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

namespace HeapLang.BindCases

/-- Singleton inputs do not suffice, even for allocation-free programs. -/
theorem singletons_miss :
    (∀ (x : Row Loc) Q, Triple (AtRow x) (checkZero false) Q ↔
      Triple (AtRow x) (checkZero true) Q) ∧
    ¬ (∀ P Q : Ctx Loc, Triple P (checkZero false) Q → Triple P (checkZero true) Q) := by
  constructor
  · intro x Q
    have eq (b) : Triple (AtRow x) (checkZero b) Q ↔
        Triple (AtRow x) (constVal x.1 ;; checkZero b) Q := by
      have agree : ∀ r, AtRow x r → ∀ y, r.has y →
          checkZero b y = (constVal x.1 ;; checkZero b) y := by
        intro r m y h
        have e : y = x := (m y).mp h
        subst y
        change _ = (pure (x.1,x.2) >>= checkZero b)
        rw [pure_bind]
      exact ⟨fun t => t.congr agree,fun t => t.congr (fun r m y u => (agree r m y u).symm)⟩
    rw [eq false,eq true,same_fixed_theory]
  · intro incl
    obtain ⟨M,t,u⟩ := group_cut_exists (Loc := Loc)
    exact after_coin_differs.2 ((t.bind (incl M _ u)).weaken (fun _ _ => trivial))

/-- A fixed precondition that permits either singleton but forbids
their union. All implications transfer from identity to a coin,
although the original postcondition itself is lost. -/
theorem alternatives_lose :
    let P := Alt (fun b : Bool => AtRow (Loc := Loc) (if b then .int 1 else .int 0,Heap.emp))
    (∀ φ ψ : Value Loc → HProp Loc,
      Triple P (ret id) (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r) →
      Triple P coin.run (fun r => Lower (Upper (Atom φ)) r → Lower (Upper (Atom ψ)) r)) ∧
    ¬ Triple P coin.run P := by
  intro P
  have points (x : Row Loc) (m : x.2 = Heap.emp) :
      Triple (AtRow x) coin.run (Plus (AtRow (.int 0,Heap.emp)) (AtRow (.int 1,Heap.emp))) := by
    obtain ⟨v,h⟩ := x
    change h = Heap.emp at m
    subst h
    rw [coin,choose_run]
    exact (Triple.const _ _).either (Triple.const _ _)
  constructor
  · apply transfer_iff_fusion.mpr
    intro Q t
    have any (b : Bool) : Q (Group.one (if b then .int 1 else .int 0,Heap.emp)) :=
      t.force (x := (if b then .int 1 else .int 0,Heap.emp)) .allFree
        ⟨b,fun _ => Iff.rfl⟩ (fun _ => Iff.rfl)
    apply Triple.alt
    intro b
    apply (points _ rfl).weaken
    rw [plus_rows]
    intro s m
    refine ⟨Bool,inferInstance,fun v => Group.one (if v then .int 1 else .int 0,Heap.emp),
      Group.ext ?_,any⟩
    intro y
    rw [m]
    constructor
    · rintro (e|e)
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    · rintro ⟨v,e⟩
      cases v
      · exact .inl e
      · exact .inr e
  · intro t
    have bad := (points (.int 0,Heap.emp) rfl).both
      (t.strengthen fun _ m => ⟨false,m⟩)
    rw [plus_rows] at bad
    obtain ⟨s,_,m,b,u⟩ := bad.test .allFree _ (fun _ => Iff.rfl)
    have a := (u _).mp ((m (.int 0,Heap.emp)).mpr (.inl rfl))
    have c := (u _).mp ((m (.int 1,Heap.emp)).mpr (.inr rfl))
    cases a.trans c.symm

end HeapLang.BindCases


namespace Requery

/-- Repeat the same allocation experiment on the restored heap. -/
def sampleTwice : Expr Loc := [heap| ({probe},{probe})]

/-- Cache one answer and report it twice. -/
def sampleOnce : Expr Loc := [heap| let: b := {probe} in (b,b)]

/-- Fill the first field with a fixed default and offer both values
in the other field. -/
def defaultFirst : Expr Loc :=
  choose [heap| (#false,#false)] [heap| (#false,#true)]

theorem twice_values (x : Row Loc) (a : Allocator Loc) (z) :
    sampleTwice.run x a z ↔ ∃ i j,
      reuse a x.2 i ∧ reuse a x.2 j ∧ z = some (.pair (.bool i) (.bool j),x.2) := by
  have code : (sampleTwice : Expr Loc).run =
      probe.run ;; input (fun v => probe.run ;; ret fun w => .pair w v) := rfl
  rw [code,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,bad⟩|⟨v,m,out⟩)
    · obtain ⟨_,_,e⟩ := (probe_eval ..).mp bad; contradiction
    obtain ⟨j,t,e⟩ := (probe_eval ..).mp m
    cases Option.some.inj e
    change (probe.run ;; ret (fun w => .pair w (.bool j))) (.bool j,x.2) a z at out
    rw [seq,extend_apply,Outcome.bind_mem] at out
    rcases out with ⟨_,bad⟩ | ⟨u,h,q⟩
    · obtain ⟨_,_,e⟩ := (probe_eval ..).mp bad; contradiction
    obtain ⟨i,r,e⟩ := (probe_eval ..).mp h
    cases Option.some.inj e
    exact ⟨i,j,r,t,q⟩
  · rintro ⟨i,j,r,t,e⟩
    refine .inr ⟨_,(probe_eval ..).mpr ⟨j,t,rfl⟩,?_⟩
    change (probe.run ;; ret (fun w => .pair w (.bool j))) (.bool j,x.2) a z
    rw [seq,extend_apply,Outcome.bind_mem]
    exact .inr ⟨_,(probe_eval ..).mpr ⟨i,r,rfl⟩,e⟩

theorem once_values (x : Row Loc) (a : Allocator Loc) (z) :
    sampleOnce.run x a z ↔ ∃ i, reuse a x.2 i ∧ z = some (.pair (.bool i) (.bool i),x.2) := by
  have code : (sampleOnce : Expr Loc).run = probe.run ;; ret (fun w => .pair w w) := by
    change (probe.run ;; input fun v => (Raw.binary Value.pair (Raw.val v) (Raw.val v)).run) = _
    simp only [Raw.binary_val]
    rfl
  rw [code,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,bad⟩|⟨v,m,out⟩)
    · obtain ⟨_,_,e⟩ := (probe_eval ..).mp bad; contradiction
    obtain ⟨i,r,e⟩ := (probe_eval ..).mp m
    cases Option.some.inj e
    exact ⟨i,r,out⟩
  · rintro ⟨i,r,e⟩
    exact .inr ⟨_,(probe_eval ..).mpr ⟨i,r,rfl⟩,e⟩

theorem default_values (x : Row Loc) (a : Allocator Loc) (z) :
    defaultFirst.run x a z ↔ ∃ j, z = some (.pair (.bool false) (.bool j),x.2) := by
  rw [defaultFirst,choose_run,either_eval]
  change (Raw.binary Value.pair (Raw.val (.bool false)) (Raw.val (.bool false))).run x a z ∨
    (Raw.binary Value.pair (Raw.val (.bool false)) (Raw.val (.bool true))).run x a z ↔ _
  rw [Raw.binary_val,Raw.binary_val]
  constructor
  · rintro (m | m)
    · exact ⟨false,m⟩
    · exact ⟨true,m⟩
  · rintro ⟨j,m⟩
    cases j
    · exact .inl m
    · exact .inr m

/-- A cached sample transfers every one-call contract. No one
original policy realizes both diagonal pairs and only those pairs. -/
theorem cache_preserves (P Q : Ctx Loc) (t : Triple P sampleTwice.run Q) :
    Triple P sampleOnce.run Q := by
  apply t.replay
  intro x a
  obtain ⟨b,h⟩ := reuse_live a x.2
  refine ⟨?_,⟨_,(once_values ..).mpr ⟨b,h,rfl⟩⟩,?_⟩
  · intro bad
    obtain ⟨_,_,e⟩ := (once_values ..).mp bad
    contradiction
  · intro y m
    obtain ⟨i,_,e⟩ := (once_values ..).mp m
    cases Option.some.inj e
    obtain ⟨c,u⟩ := realize x.2 i
    refine ⟨c,fun z => ?_⟩
    simp [twice_values,u]

theorem cache_requires_union (x : Row Loc) :
    (∃ A : Group (Allocator Loc), ∀ z, sampleOnce.run x .allFree z ↔
      ∃ a, A.has a ∧ sampleTwice.run x a z) ∧
    ¬ ∃ a, sampleOnce.run x .allFree = sampleTwice.run x a := by
  have one : fromInput (fun _ => sampleOnce) = (sampleOnce : Expr Loc).run := rfl
  have two : fromInput (fun _ => sampleTwice) = (sampleTwice : Expr Loc).run := rfl
  have ok (a) : ¬ sampleTwice.run x a none ∧ ∃ y, sampleTwice.run x a (some y) := by
    obtain ⟨b,h⟩ := reuse_live a x.2
    refine ⟨?_,⟨_,(twice_values ..).mpr ⟨b,b,h,h,rfl⟩⟩⟩
    intro bad
    obtain ⟨_,_,_,_,e⟩ := (twice_values ..).mp bad
    contradiction
  have criterion := theory_iff_unions (Loc := Loc) (fun _ => sampleTwice) (fun _ => sampleOnce)
  rw [two,one] at criterion
  refine ⟨criterion.mp cache_preserves ⟨x,ok⟩ x (fun a => (ok a).1) _,?_⟩
  rintro ⟨a,h⟩
  have every (b : Bool) : reuse a x.2 b := by
    have o : sampleOnce.run x .allFree (some (.pair (.bool b) (.bool b),x.2)) :=
      (once_values ..).mpr ⟨b,reuse_all _ _,rfl⟩
    rw [h] at o
    obtain ⟨i,j,m,_,e⟩ := (twice_values ..).mp o
    cases e; exact m
  have extra : sampleTwice.run x a (some (.pair (.bool false) (.bool true),x.2)) :=
    (twice_values ..).mpr ⟨_,_,every _,every _,rfl⟩
  rw [← h] at extra
  obtain ⟨_,_,e⟩ := (once_values ..).mp extra
  cases e

private theorem default_total :
    Triple (fun _ => True) (defaultFirst : Expr Loc).run (fun _ => True) := by
  apply (Triple.each (p := fun _ _ => True) (q := fun _ _ => True) ?_).consequence
  · exact fun _ _ => upper_atom.mpr fun _ _ => trivial
  · exact fun _ _ => trivial
  intro x _ a
  refine ⟨?_,⟨_,(default_values ..).mpr ⟨false,rfl⟩⟩,fun _ _ => trivial⟩
  intro bad
  obtain ⟨_,e⟩ := (default_values ..).mp bad
  contradiction

/-- All upper and lower bounds transfer separately, for arbitrary
context assertions inside the modalities. -/
theorem default_bounds (P Q : Ctx Loc) :
    (Triple P sampleTwice.run (Upper Q) → Triple P defaultFirst.run (Upper Q)) ∧
    (Triple P sampleTwice.run (Lower Q) → Triple P defaultFirst.run (Lower Q)) := by
  constructor
  · rintro t X ⟨r,h,p⟩
    obtain ⟨s,m,_⟩ := default_total.run h trivial
    obtain ⟨v,n,w,le,q⟩ := t.run (fixed_sees .allFree r) p
    refine ⟨s,m,w,Group.incl_trans ?_ le,q⟩
    intro y u
    obtain ⟨a,x,hx,o⟩ := (exit_iff m y).mp u
    obtain ⟨b,g⟩ := (default_values ..).mp o
    exact (fixed_exit n y).mpr
      ⟨x,seen h hx,(twice_values ..).mpr ⟨_,_,reuse_all _ _,reuse_all _ _,g⟩⟩
  · rintro t X ⟨r,h,p⟩
    obtain ⟨s,m,_⟩ := default_total.run h trivial
    let Y : Collect Loc := fun a z =>
      ∃ x, r.has x ∧ z = some x ∧ ∀ b, reuse a x.2 b ↔ b = false
    have hy : Sees Y r := by
      constructor
      · rintro ⟨_,_,_,e,_⟩; contradiction
      · intro x; constructor
        · rintro ⟨_,_,u,e,_⟩; cases Option.some.inj e; exact u
        · intro u
          obtain ⟨a,o⟩ := realize x.2 false
          exact ⟨a,x,u,rfl,o⟩
    obtain ⟨v,n,w,le,q⟩ := t.run hy p
    refine ⟨s,m,w,Group.incl_trans le ?_,q⟩
    intro y u
    obtain ⟨a,x,⟨i,hx,e,b⟩,o⟩ := (exit_iff n y).mp u
    cases Option.some.inj e
    obtain ⟨j,k,c,d,g⟩ := (twice_values ..).mp o
    cases (b _).mp c
    obtain ⟨a',hit⟩ := origin h hx
    exact (exit_iff m y).mpr ⟨a',_,hit,(default_values ..).mpr ⟨k,g⟩⟩

/-- A single implication between possible results separates the
implementations. The two occurrences share the policy, not the choice. -/
theorem default_misses :
    let Q := fun s : Cap Loc =>
      Lower (AtRow (.pair (.bool false) (.bool true),Heap.emp)) s →
      Lower (AtRow (.pair (.bool true) (.bool false),Heap.emp)) s
    Triple (UnitAtom emp) sampleTwice.run Q ∧ ¬ Triple (UnitAtom emp) defaultFirst.run Q := by
  intro Q
  rw [unit_emp]
  constructor
  · rintro X ⟨s,h,p⟩
    have e : s = Group.one (.unit,Heap.emp) := (atRow_iff ..).mp p
    subst s
    let x : Row Loc := (.unit,Heap.emp)
    obtain ⟨a,k⟩ := origin h (x := x) rfl
    obtain ⟨b,l⟩ := reuse_live a x.2
    have live : ∃ y, observe (extend sampleTwice.run X) (some y) :=
      ⟨_,a,step.mpr ⟨_,k,(twice_values ..).mpr ⟨b,b,l,l,rfl⟩⟩⟩
    let r : Cap Loc := ⟨_,live⟩
    have outs : Sees (extend sampleTwice.run X) r := by
      refine ⟨safe_extend h ?_,fun _ => Iff.rfl⟩
      intro a y m bad
      obtain ⟨_,_,_,_,g⟩ := (twice_values ..).mp bad
      contradiction
    refine ⟨r,outs,?_⟩
    intro u
    obtain ⟨c,v,n,o⟩ := (exit_iff outs _).mp (lower_atRow.mp u)
    have eq : v = (.unit,Heap.emp) := seen h n
    subst v
    obtain ⟨j,k,t,w,g⟩ := (twice_values ..).mp o
    cases g
    exact lower_atRow.mpr ((exit_iff outs _).mpr
      ⟨c,_,n,(twice_values ..).mpr ⟨_,_,w,t,rfl⟩⟩)
  · intro t
    obtain ⟨s,m,q⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    have u := q (lower_atRow.mpr ((m.mem _).mp ((default_values ..).mpr ⟨true,rfl⟩)))
    obtain ⟨_,e⟩ := (default_values ..).mp ((m.mem _).mpr (lower_atRow.mp u))
    cases e

/-- Even at a single entry, a valid public cut can require more than
a convex intermediate assertion. The identity suffix checks only
the implication between the two mixed answers from default_misses. -/
theorem needs_nonconvex_cut :
    let Q := fun s : Cap Loc =>
      Lower (AtRow (.pair (.bool false) (.bool true),Heap.emp)) s →
      Lower (AtRow (.pair (.bool true) (.bool false),Heap.emp)) s
    HasCut (UnitAtom emp) sampleTwice.run (CSL.ret id) Q ∧
    ¬ ∃ M, (∀ r s t, M r → M t → r ≤ s → s ≤ t → M s) ∧
      Triple (UnitAtom emp) sampleTwice.run M ∧ Triple M (CSL.ret id) Q := by
  intro Q
  obtain ⟨ok,bad⟩ := default_misses (Loc := Loc)
  refine ⟨⟨Q,ok,Triple.identity _⟩,?_⟩
  rintro ⟨M,c,a,b⟩
  have pass := default_bounds (UnitAtom emp) M
  have hi := pass.1 (a.weaken fun r m => ⟨r,Group.incl_refl _,m⟩)
  have lo := pass.2 (a.weaken fun r m => ⟨r,Group.incl_refl _,m⟩)
  have t := hi.both lo
  rw [bounds_iff_convex.mpr c] at t
  have le := triple_iff_wp.mp b
  rw [wp_identity] at le
  exact bad (t.weaken le)

end Requery

end
end CSL
