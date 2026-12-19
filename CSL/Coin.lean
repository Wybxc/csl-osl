import CSL.Total
import CSL.BindCases
import CSL.Hiding

/-! The total control experiment instantiated in the public semantics.
The only code needed here is choose 0 1 followed by return of its answer.
The two columns of heaps must agree even though no heap is accessed. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- A nonempty set per input row, valid for all policies, suffices to
reduce triples to direct images. No choice of a new policy at a cut. -/
theorem Total.triple_iff {f : Comp Loc} {d : Row Loc → Cap Loc}
    (total : ∀ x a, Represents (f x a) (d x)) (P Q : Ctx Loc) :
    Triple P f Q ↔ ∀ r, P r → Q (Total.run d r) := by
  have out {X : Collect Loc} {r : Cap Loc} (h : Sees X r) :
      Sees (extend f X) (Total.run d r) := by
    apply sees_extend h (fun a x _ => (total x a).safe)
    intro y
    constructor
    · rintro ⟨x,m,t⟩
      obtain ⟨a,u⟩ := origin h m
      exact ⟨a,x,u,((total x a).mem y).mpr t⟩
    · rintro ⟨a,x,u,t⟩
      exact ⟨x,seen h u,((total x a).mem y).mp t⟩
  constructor
  · intro t r p
    exact (sat_iff (out (spread_sees r)) Q).mp (t _ ⟨_,spread_sees r,p⟩)
  · rintro t X ⟨r,h,p⟩
    exact ⟨_,out h,t r p⟩

/-- Ordinary fixed-argument triples with singleton heaps and exact
posts suffice. The second computation need not be assumed total. -/
theorem Total.fixed_theory {f g : Comp Loc} {d : Row Loc → Cap Loc}
    (total : ∀ x a, Represents (f x a) (d x))
    (transfer : ∀ v h (q : Value Loc → HProp Loc),
      Triple (UnitAtom fun u => u = h) (constVal v ;; f) (Atom q) →
      Triple (UnitAtom fun u => u = h) (constVal v ;; g) (Atom q)) : f = g := by
  simp only [Triple.fixed_arg] at transfer
  funext x a z
  have t : Triple (Atom fun v h => v = x.1 ∧ h = x.2) f (Atom (Function.curry (d x).has)) := by
    apply (Total.triple_iff total _ _).mpr
    intro r hr
    have e : r = Group.one x := by
      ext y
      exact (hr y).trans Prod.ext_iff.symm
    rw [e,Total.run_one,atom_has]
  obtain ⟨s,u,q⟩ := (transfer _ _ _ t).test a x (by intro y; exact Prod.ext_iff)
  rw [atom_has] at q
  subst s
  apply propext
  cases z with
  | none => exact iff_of_false (total x a).safe u.safe
  | some y => exact ((total x a).mem y).trans (u.mem y).symm

namespace HeapLang.BindCases

/-- Two columns indexed by the observable labels, with arbitrary
nonempty sets of background heaps. -/
def table (s t : Group (Heap Loc)) : Cap Loc :=
  (s.image (fun h => (Value.int 0,h))).union (t.image (fun h => (Value.int 1,h)))

def paired (W : HCtx Loc) : Ctx Loc :=
  Sep (Plus (AtRow (.int 0,Heap.emp)) (AtRow (.int 1,Heap.emp))) W

private theorem paired_iff (W : HCtx Loc) (r : Cap Loc) :
    paired W r ↔ ∃ s, W s ∧ r = table s s := by
  let k : Cap Loc := (Group.one (.int 0,Heap.emp)).union (Group.one (.int 1,Heap.emp))
  have eq (s : Group (Heap Loc)) : tensor k s = table s s := by
    ext y
    simp [tensor,k,Group.union,Group.one,table,Group.image,attach,or_and_right,exists_or]
  constructor
  · rintro ⟨q,s,_,rfl,h,m⟩
    rw [plus_rows] at h
    have e : q = k := Group.ext h
    exact ⟨s,m,e.symm ▸ eq s⟩
  · rintro ⟨s,m,rfl⟩
    refine ⟨k,s,?_,(eq s).symm,?_,m⟩
    · rintro _ _ (rfl|rfl) _ <;> exact Heap.emp_disj _
    · rw [plus_rows]
      exact fun _ => Iff.rfl

theorem coin_total (x : Row Loc) (a : Allocator Loc) :
    Represents (coin.run x a) (table (.one x.2) (.one x.2)) := by
  rw [coin,choose_run]
  constructor
  · rw [either_eval]
    exact fun h => h.elim nofun nofun
  · intro y
    rw [either_eval]
    change some y = some (.int 0,x.2) ∨ some y = some (.int 1,x.2) ↔ _
    simp [table,Group.one,Group.union,Group.image]

private theorem coin_image (r : Cap Loc) :
    Total.run (fun x : Row Loc => table (.one x.2) (.one x.2)) r =
      table (r.image Prod.snd) (r.image Prod.snd) := by
  ext y
  simp [Total.run,table,Group.union,Group.image,Group.one,and_or_left,exists_or]
  apply or_congr <;> constructor
  all_goals
    first
    | rintro ⟨a,b,h,e⟩; exact ⟨b,⟨a,h⟩,e⟩
    | rintro ⟨b,⟨a,h⟩,e⟩; exact ⟨a,b,h,e⟩

private theorem id_iff (P Q : Ctx Loc) : Triple P (CSL.ret id) Q ↔ P ⊢ᶜ Q := by
  constructor
  · intro t r m
    have h := t _ ⟨r,spread_sees r,m⟩
    change Sat (observe ((spread r >>= pure) : Collect Loc)) Q at h
    rw [bind_pure] at h
    exact (sat_iff (spread_sees r) _).mp h
  · exact fun e => (Triple.identity P).weaken e

/-- Exactly the obligations on any cut at this particular let. This
quantifies over all possible intermediate assertions, not one program
annotation. The conclusion may be any predicate whatsoever. -/
theorem coin_cut_iff (W : HCtx Loc) (M Q : Ctx Loc) :
    Triple (Sep (UnitAtom emp) W) coin.run M ∧ Triple M (CSL.ret id) Q ↔
      (∀ s, W s → M (table s s)) ∧ M ⊢ᶜ Q := by
  rw [Total.triple_iff coin_total,id_iff]
  simp only [coin_image,unit_sep]
  constructor
  · rintro ⟨t,u⟩
    refine ⟨?_,u⟩
    intro s m
    let r : Cap Loc := s.image (fun h => (Value.unit,h))
    have e : r.image Prod.snd = s := by ext h; simp [r,Group.image]
    have h := t r ⟨e.symm ▸ m,by rintro _ ⟨_,_,rfl⟩; rfl⟩
    rwa [e] at h
  · rintro ⟨t,u⟩
    exact ⟨fun r p => t _ p.1,u⟩

private theorem paired_first (W : HCtx Loc) :
    Triple (Sep (UnitAtom emp) W) coin.run (paired W) :=
  ((coin_cut_iff W (paired W) (paired W)).mpr
    ⟨fun s h => (paired_iff W _).mpr ⟨s,h,rfl⟩,fun _ m => m⟩).1

theorem paired_cut (W : HCtx Loc) :
    HasCut (Sep (UnitAtom emp) W) coin.run (CSL.ret id) (paired W) :=
  ⟨paired W,paired_first W,Triple.identity _⟩

private theorem table_inj {s t u v : Group (Heap Loc)}
    (e : table s t = table u v) : s = u ∧ t = v := by
  constructor
  · ext h
    have m := congrArg (fun r : Cap Loc => r.has (.int 0,h)) e
    simpa [table,Group.image,Group.union] using m
  · ext h
    have m := congrArg (fun r : Cap Loc => r.has (.int 1,h)) e
    simpa [table,Group.image,Group.union] using m

/-- Every usable background group requires a distinct effective parameter
value, even if the tail has the full joint logic. No limitation on how
the independently checked predicates depend on the support. -/
theorem paired_lower_bound {A : Type} {W : HCtx Loc} (M : A → Ctx Loc)
    (closed : ∀ a, recombine (M a) ⊢ᶜ M a)
    (first : Triple (Sep (UnitAtom emp) W) coin.run (Alt M))
    (last : Triple (Alt M) (CSL.ret id) (paired W)) :
    ∃ pick : {s // W s} → A, (∀ i, M (pick i) (table i.val i.val)) ∧
      ∀ i j, pick i = pick j → i = j := by
  obtain ⟨head,tail⟩ := (coin_cut_iff W _ _).mp ⟨first,last⟩
  apply diagonal_cover (fun i : {s // W s} => i.val) (fun _ _ h => Subtype.ext h) M closed
  intro i j
  constructor
  · intro m
    obtain ⟨u,_,e⟩ := (paired_iff W _).mp (tail m)
    obtain ⟨l,r⟩ := table_inj (s := i.val) (t := j.val) e
    exact l.trans r.symm
  · intro h
    change Alt M (table i.val j.val)
    rw [h]; exact head j.val j.property

/-- The bound is attained. Index each exact table by its background
group. Any larger parameter type also works, leaving spare cases empty. -/
theorem paired_cases_iff (A : Type) (W : HCtx Loc) :
    (∃ M : A → Ctx Loc, (∀ a, recombine (M a) ⊢ᶜ M a) ∧
      Triple (Sep (UnitAtom emp) W) coin.run (Alt M) ∧
      Triple (Alt M) (CSL.ret id) (paired W)) ↔
    ∃ pick : {s // W s} → A, ∀ i j, pick i = pick j → i = j := by
  constructor
  · rintro ⟨M,closed,t,u⟩
    obtain ⟨pick,_,inj⟩ := paired_lower_bound M closed t u
    exact ⟨pick,inj⟩
  · rintro ⟨pick,inj⟩
    let M (a : A) : Ctx Loc := fun r =>
      ∃ i, pick i = a ∧ Atom (Function.curry (table i.val i.val).has) r
    refine ⟨M,?_,(coin_cut_iff W _ _).mpr ?_⟩
    · intro a r m
      obtain ⟨⟨v,h⟩,u⟩ := r.live
      obtain ⟨s,⟨i,e,q⟩,dom,_⟩ := m v ⟨h,u⟩
      refine ⟨i,e,?_⟩
      intro y
      have col (live : ∃ z, r.has (y.1,z)) : r.has y ↔ s.has y := by
        obtain ⟨t,⟨j,d,w⟩,_,c⟩ := m y.1 live
        have eq := inj i j (e.trans d.symm)
        subst j
        rw [atom_has] at q w
        rw [← q] at w
        rw [← w]
        exact c y.2
      rw [← q y]
      exact ⟨fun z => (col ⟨y.2,z⟩).mp z,
        fun z => (col ((dom _).mpr ⟨y.2,z⟩)).mpr z⟩
    · constructor
      · exact fun s h => ⟨_,⟨s,h⟩,rfl,atom_has.mpr rfl⟩
      · rintro r ⟨_,i,_,e⟩
        exact (paired_iff W r).mpr ⟨i.val,i.property,atom_has.mp e⟩

/-- A single independent cut exists exactly when the allowed background
group is determined in advance, including the vacuous case. -/
theorem paired_single_iff (W : HCtx Loc) :
    (∃ M : Ctx Loc, (recombine M ⊢ᶜ M) ∧
      Triple (Sep (UnitAtom emp) W) coin.run M ∧
      Triple M (CSL.ret id) (paired W)) ↔
    ∀ s t, W s → W t → s = t := by
  constructor
  · rintro ⟨M,closed,t,u⟩ s v h g
    obtain ⟨_,inj⟩ := (paired_cases_iff Unit W).mp
      ⟨fun _ => M,fun _ => closed,t.weaken fun _ m => ⟨(),m⟩,
        u.strengthen (by rintro _ ⟨_,m⟩; exact m)⟩
    exact congrArg Subtype.val (inj ⟨s,h⟩ ⟨v,g⟩ rfl)
  · intro unique
    obtain ⟨M,c,t,u⟩ := (paired_cases_iff Unit W).mpr
      ⟨fun _ => (),fun i j _ => Subtype.ext (unique i.val j.val i.property j.property)⟩
    exact ⟨M (),c (),t.weaken (by rintro _ ⟨⟨⟩,m⟩; exact m),
      u.strengthen fun _ h => ⟨(),h⟩⟩

/-- The heap has one cell whose contents are a bit. Even a single
heap per input group suffices to separate independent from joint cuts. -/
theorem paired_bit (p : Loc) :
    let W : HCtx Loc := fun s => ∃ b, s = Group.one (Heap.cell p (.bool b))
    HasCut (Sep (UnitAtom emp) W) coin.run (CSL.ret id) (paired W) ∧
      ¬ ∃ M : Ctx Loc, (recombine M ⊢ᶜ M) ∧
        Triple (Sep (UnitAtom emp) W) coin.run M ∧
        Triple M (CSL.ret id) (paired W) := by
  intro W
  refine ⟨paired_cut W,?_⟩
  rw [paired_single_iff]
  intro e
  have bad := e _ _ ⟨false,rfl⟩ ⟨true,rfl⟩
  have h : Heap.cell p (.bool false) = Heap.cell p (.bool true) := by
    change (Group.one (Heap.cell p (.bool true))).has (Heap.cell p (.bool false))
    rw [← bad]; rfl
  have := congrArg (fun g : Heap Loc => g.get p) h
  simp at this

/-- The matching upper bound also works with genuinely isolated calls.
Pass the shared heap group as a logical parameter to the derived
dependent let rule, then hide each active label in the output atom. -/
theorem paired_by_fixed (W : HCtx Loc) :
    Triple (Sep (UnitAtom emp) W) [heap| let: x := {coin} in x].run (paired W) := by
  let F (i : {s // W s}) := Function.curry (table i.val i.val).has
  let D (i : {s // W s}) (x y : Value Loc) (h : Heap Loc) := y = x ∧ F i x h
  have first : Triple (Sep (UnitAtom emp) W) coin.run (Alt fun i => Atom (F i)) := by
    apply (paired_first W).weaken
    intro r m
    obtain ⟨s,h,e⟩ := (paired_iff W r).mp m
    exact ⟨⟨s,h⟩,atom_has.mpr e⟩
  have body (i : {s // W s}) (x : Value Loc) (_ : ∃ h, F i x h) :
      Triple (UnitAtom (F i x)) (constVal x ;; CSL.ret id) (Atom (D i x)) :=
    (Triple.fixed_arg x (F i x)).mpr (Triple.identity _)
  change Triple _ (coin.run ;; CSL.ret id) _
  apply (first.bind_cases body).weaken
  rintro r ⟨i,m⟩
  apply (paired_iff W _).mpr
  refine ⟨i.val,i.property,?_⟩
  ext y
  rw [m y]
  constructor
  · rintro ⟨x,_,e,u⟩
    change y.1 = x at e
    subst x
    exact u
  · exact fun t => ⟨y.1,⟨y.2,t⟩,rfl,t⟩

end HeapLang.BindCases
end
end CSL
