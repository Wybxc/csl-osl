import CSL.Intervals

/-! How many rows must a single test inspect jointly? This is a
property of existing assertions. No restriction on program formation
or on the class of available row predicates is imposed. -/
namespace CSL
noncomputable section
variable {Loc I J : Type} [InfiniteLoc Loc] {Q P : Ctx Loc} {g : Comp Loc}

/-- If every tuple in the group belongs to a submodel in the group,
then the group itself is a model. Repetitions are allowed. -/
def ClosedUnderCovers (I : Type) (Q : Ctx Loc) : Prop :=
  ∀ r : Cap Loc, (∀ x : I → Row Loc, (∀ i, r.has (x i)) →
    ∃ s : Cap Loc, s ≤ r ∧ Q s ∧ ∀ i, s.has (x i)) → Q r

/-- A joint hit implication holds on the group if every tuple of
witnesses fits inside a submodel where the implication is known. -/
theorem cover_iff_implications (I : Type) (Q : Ctx Loc) (r : Cap Loc) :
    (∀ x : I → Row Loc, (∀ i, r.has (x i)) →
      ∃ s : Cap Loc, s ≤ r ∧ Q s ∧ ∀ i, s.has (x i)) ↔
    ∀ (A : I → Value Loc → HProp Loc) (B : Value Loc → HProp Loc),
      (Q ⊢ᶜ fun s => (∀ i, Lower (Upper (Atom (A i))) s) → Lower (Upper (Atom B)) s) →
      (∀ i, Lower (Upper (Atom (A i))) r) → Lower (Upper (Atom B)) r := by
  constructor
  · intro c A B imp hits
    obtain ⟨x,h⟩ := Classical.axiomOfChoice fun i => lower_upper_atom.mp (hits i)
    obtain ⟨s,d,m,e⟩ := c x (fun i => (h i).1)
    obtain ⟨y,u,t⟩ := lower_upper_atom.mp
      (imp m (fun i => lower_upper_atom.mpr ⟨_,e i,(h i).2⟩))
    exact lower_upper_atom.mpr ⟨y,d u,t⟩
  · intro all x h
    apply Classical.byContradiction; intro bad
    let A := fun i v l => (v,l) = x i
    let B := fun v l => ¬ r.has (v,l)
    have imp : Q ⊢ᶜ fun s => (∀ i, Lower (Upper (Atom (A i))) s) →
        Lower (Upper (Atom B)) s := by
      intro s u hits
      apply Classical.byContradiction; intro no
      apply bad
      refine ⟨s,?_,u,?_⟩
      · intro y e
        exact Classical.byContradiction fun k => no (lower_upper_atom.mpr ⟨y,e,k⟩)
      · intro i
        obtain ⟨y,m,k⟩ := lower_upper_atom.mp (hits i)
        have e : y = x i := k
        exact e ▸ m
    obtain ⟨y,m,t⟩ := lower_upper_atom.mp
      (all A B imp (fun i => lower_upper_atom.mpr ⟨_,h i,rfl⟩))
    exact t m

/-- The number of clauses is unrestricted. Only the index of the
antecedent of an individual clause is fixed. -/
theorem closed_iff_implications :
    ClosedUnderCovers I Q ↔
      ∃ (J : Type) (A : J → I → Value Loc → HProp Loc) (B : J → Value Loc → HProp Loc),
        Q = AllOf fun j r =>
          (∀ i, Lower (Upper (Atom (A j i))) r) → Lower (Upper (Atom (B j))) r := by
  constructor
  · intro c
    let J := {p : (I → Value Loc → HProp Loc) × (Value Loc → HProp Loc) //
      Q ⊢ᶜ fun r => (∀ i, Lower (Upper (Atom (p.1 i))) r) → Lower (Upper (Atom p.2)) r}
    refine ⟨J,fun t => t.val.1,fun t => t.val.2,?_⟩
    funext r; apply propext
    refine ⟨fun m t => t.property m,fun all => c r ((cover_iff_implications ..).mpr ?_)⟩
    exact fun A B h => all ⟨(A,B),h⟩
  · rintro ⟨J,A,B,rfl⟩ r cover j
    exact (cover_iff_implications ..).mp cover (A j) (B j) (fun _ h => h j)

/-- For one antecedent the cover condition recovers precisely closure
under nonempty unions, as expressed by the existing fusion modality. -/
theorem closed_unit_iff : ClosedUnderCovers Unit Q ↔ Fusion Q ⊢ᶜ Q := by
  constructor
  · intro c r h; apply c
    intro x m
    obtain ⟨s,d,p,t⟩ := fusion_iff_tests.mp h (fun v l => (v,l) = x ())
      (lower_upper_atom.mpr ⟨_,m (),rfl⟩)
    obtain ⟨y,n,u⟩ := lower_upper_atom.mp t
    have e : y = x () := u
    exact ⟨s,d,p,fun i => by cases i; exact e ▸ n⟩
  · intro c r cover; apply c
    apply fusion_iff_tests.mpr
    intro φ h
    obtain ⟨y,m,n⟩ := lower_upper_atom.mp h
    obtain ⟨s,d,p,u⟩ := cover (fun _ => y) (fun _ => m)
    exact ⟨s,d,p,lower_upper_atom.mpr ⟨y,u (),n⟩⟩

/-- Restrict the real indexing, keeping the original allocator of
each contributing source. Different targets may come from the very
same source, and unrelated sources may have no exit at all. -/
theorem ClosedUnderCovers.wp [Nonempty I] (c : ClosedUnderCovers I Q) (g : Comp Loc) :
    ClosedUnderCovers I (CSL.wp g Q) := by
  intro r cover
  apply wp_iff.mpr
  intro X h
  obtain ⟨i⟩ := ‹Nonempty I›
  have safe : ¬ observe (extend g X) none := by
    apply safe_extend h
    intro a x m
    obtain ⟨s,d,p,u⟩ := cover (fun _ => x) (fun _ => seen h m)
    obtain ⟨_,v,_⟩ := wp_iff.mp p _ (restrict_sees h d)
    exact step_safe v ((restrict_mem ..).mpr ⟨m,u i⟩)
  obtain ⟨x,hx⟩ := r.live
  obtain ⟨s,d,p,_⟩ := cover (fun _ => x) (fun _ => hx)
  obtain ⟨t,v,_⟩ := wp_iff.mp p _ (restrict_sees h d)
  obtain ⟨y,m⟩ := t.live
  obtain ⟨a,z,u,b⟩ := (exit_iff v y).mp m
  let o : Cap Loc := ⟨fun y => observe (extend g X) (some y),y,a,
    step.mpr ⟨z,restrict_sub _ _ u,b⟩⟩
  have e : Sees (extend g X) o := ⟨safe,fun _ => Iff.rfl⟩
  refine ⟨o,e,c o ?_⟩
  intro ys ok
  have source (j) : ∃ x, r.has x ∧ ∃ a, X a (some x) ∧ g x a (some (ys j)) := by
    obtain ⟨a,x,m,t⟩ := (exit_iff e _).mp (ok j)
    exact ⟨x,seen h m,a,m,t⟩
  obtain ⟨xs,atX⟩ := Classical.axiomOfChoice source
  obtain ⟨l,k,w,inside⟩ := cover xs (fun j => (atX j).1)
  obtain ⟨b,u,goal⟩ := wp_iff.mp w _ (restrict_sees h k)
  refine ⟨b,exits_mono (restrict_sub _ _) u e,goal,?_⟩
  intro j
  obtain ⟨a,i,m⟩ := (atX j).2
  exact (exit_iff u _).mpr ⟨a,_,(restrict_mem ..).mpr ⟨i,inside j⟩,m⟩

theorem joint_middle_iff [Nonempty I] :
    (∀ P f g, HasCut P f g Q →
      ∃ M, ClosedUnderCovers I M ∧ Triple P f M ∧ Triple M g Q) ↔
      ClosedUnderCovers I Q := by
  constructor
  · intro t
    have c := (middle_forms_iff (ClosedUnderCovers I) (CSL.ret id) Q).mp
      (fun P f => t P f _)
    rw [wp_identity] at c; exact c
  · exact fun c _ _ g t => (middle_forms_iff _ g _).mpr (c.wp g) _ _ t

/-- A particular client needs only the closure of the actual
intermediate groups. This statement also works for empty I. -/
theorem joint_cut_iff {f : Comp Loc} :
    (∃ M, ClosedUnderCovers I M ∧ Triple P f M ∧ Triple M g Q) ↔
    Triple P f (fun _ => True) ∧
      Triple (fun r => ∀ x : I → Row Loc, (∀ i, r.has (x i)) →
        ∃ s : Cap Loc, s ≤ r ∧ Reach P f s ∧ ∀ i, s.has (x i)) g Q := by
  constructor
  · rintro ⟨M,c,u,v⟩
    refine ⟨u.weaken (fun _ _ => trivial),v.strengthen ?_⟩
    intro r cover
    apply c
    intro x m
    obtain ⟨s,d,q,p⟩ := cover x m
    exact ⟨s,d,reach_le u q,p⟩
  · rintro ⟨t,v⟩
    refine ⟨_,?_,triple_iff_reach.mpr ⟨t,?_⟩,v⟩
    · intro r cover x m
      obtain ⟨s,d,h,p⟩ := cover x m
      obtain ⟨l,i,q,u⟩ := h x p
      exact ⟨l,Group.incl_trans i d,q,u⟩
    · exact fun r a _ h => ⟨r,Group.incl_refl _,a,h⟩

/-- Sharp bound within conjunctions of joint hit implications.
Allowing every group predicate requires tuples large enough to enumerate
all rows. There is no bound here on arbitrary CSL formulas. -/
theorem all_covers_iff [Nonempty I] :
    (∀ Q : Ctx Loc, ClosedUnderCovers I Q) ↔
      ∃ e : I → Row Loc, ∀ y, ∃ i, e i = y := by
  constructor
  · intro all
    let r : Cap Loc := ⟨fun _ => True,(.unit,.emp),trivial⟩
    let Q : Ctx Loc := fun s => ¬ ∀ y, s.has y
    apply Classical.byContradiction; intro bad
    apply all Q r _ (fun _ => trivial)
    intro x _
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨⟨fun y => ∃ j, x j = y,_,i,rfl⟩,fun _ _ => trivial,
      fun h => bad ⟨x,h⟩,fun j => ⟨j,rfl⟩⟩
  · rintro ⟨e,h⟩ Q r c
    classical
    obtain ⟨z,m⟩ := r.live
    let x (i) := if r.has (e i) then e i else z
    have own (i) : r.has (x i) := by
      unfold x; split
      · assumption
      · exact m
    obtain ⟨s,d,u,k⟩ := c x own
    have eq : s = r := by
      apply Group.eq_of_incl d
      intro y hy
      obtain ⟨j,rfl⟩ := h y
      simpa only [x,ite_eq_left hy] using k j
    exact eq ▸ u

theorem ClosedUnderCovers.more (h : ClosedUnderCovers I Q)
    (p : J → I) (onto : ∀ i, ∃ j, p j = i) : ClosedUnderCovers J Q := by
  intro r cover
  apply h
  intro x m
  obtain ⟨s,d,t,k⟩ := cover (fun j => x (p j)) (fun j => m (p j))
  refine ⟨s,d,t,?_⟩
  intro i; obtain ⟨j,rfl⟩ := onto i; exact k j

theorem ClosedUnderCovers.both (u : ClosedUnderCovers I P) (v : ClosedUnderCovers I Q) :
    ClosedUnderCovers I (Both P Q) := by
  intro r cover
  constructor
  · apply u; intro x h
    obtain ⟨s,d,a,b⟩ := cover x h
    exact ⟨s,d,a.1,b⟩
  · apply v; intro x h
    obtain ⟨s,d,a,b⟩ := cover x h
    exact ⟨s,d,a.2,b⟩

/-- A simple strict hierarchy. A cap of n distinct return values is
downward closed and can be violated by n+1 rows, but never by n rows.
The lower bound concerns a single layer of joint implications. -/
theorem distinct_returns (Loc : Type) [InfiniteLoc Loc] {n : Nat} (pos : 0 < n) :
    let Q := fun s : Cap Loc => ¬ ∃ x : Fin (n+1) → Row Loc,
      (∀ i, s.has (x i)) ∧ (∀ i j, (x i).1 = (x j).1 → i = j)
    ClosedUnderCovers (Fin (n+1)) Q ∧ ¬ ClosedUnderCovers (Fin n) Q := by
  intro Q
  constructor
  · rintro r cover ⟨x,h,i⟩
    obtain ⟨s,_,m,b⟩ := cover x h
    exact m ⟨x,b,i⟩
  · intro c
    let x : Fin (n+1) → Row Loc := fun i => (.int i.val,.emp)
    let r : Cap Loc := ⟨fun y => ∃ i, x i = y,_,0,rfl⟩
    have different (i j) (h : (x i).1 = (x j).1) : i = j :=
      Fin.ext (Int.ofNat.inj (Value.int.inj h))
    apply c r _ ⟨x,fun i => ⟨i,rfl⟩,different⟩
    intro f kept
    have sub (y) (h : ∃ i, f i = y) : r.has y := by
      obtain ⟨i,rfl⟩ := h
      exact kept i
    refine ⟨⟨fun y => ∃ i, f i = y,_,⟨0,pos⟩,rfl⟩,fun y => sub y,?_,fun i => ⟨i,rfl⟩⟩
    rintro ⟨y,p,inj⟩
    let names := (List.finRange (n+1)).map (fun i => (y i).1)
    have unique : names.Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {i j} ne e => ne (inj i j e)) (List.nodup_finRange _)
    have subset : names ⊆ (List.finRange n).map (fun i => (f i).1) := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨j,e⟩ := p i
      exact List.mem_map.mpr ⟨j,List.mem_finRange _,congrArg Prod.fst e⟩
    have bad := unique.length_le_of_subset subset
    simp [names] at bad
    omega

/-- A choice of upper bounds means that the rows must share some
acceptable parameter. For this shape the cover condition is precisely
the intersection property for the parameter sets of the rows. -/
theorem common_upper_iff [Nonempty I] (B : J → Value Loc → HProp Loc) :
    ClosedUnderCovers I (Alt fun j => Upper (Atom (B j))) ↔
      ∀ r : Cap Loc, (∀ x : I → Row Loc, (∀ i, r.has (x i)) →
        ∃ j, ∀ i, row (B j) (x i)) → ∃ j, ∀ x, r.has x → row (B j) x := by
  constructor
  · intro c r h
    obtain ⟨i⟩ := ‹Nonempty I›
    have t : (Alt fun j => Upper (Atom (B j))) r := by
      apply c
      intro x m
      obtain ⟨j,u⟩ := h x m
      let s : Cap Loc := ⟨fun y => ∃ a, x a = y,_,i,rfl⟩
      refine ⟨s,?_,⟨j,upper_atom.mpr ?_⟩,fun a => ⟨a,rfl⟩⟩
      · rintro _ ⟨a,rfl⟩; exact m a
      · rintro _ ⟨a,rfl⟩; exact u a
    obtain ⟨j,p⟩ := t
    exact ⟨j,fun _ m => upper_atom.mp p m⟩
  · intro h r cover
    obtain ⟨j,u⟩ := h r (fun x m => by
      obtain ⟨s,_,⟨j,b⟩,e⟩ := cover x m
      exact ⟨j,fun i => upper_atom.mp b (e i)⟩)
    exact ⟨j,upper_atom.mpr u⟩

/-- For a partial key, two rows suffice. An entry without a key
is rejected by testing it twice. -/
theorem common_key (K : Value Loc → J → Prop)
    (unique : ∀ v i j, K v i → K v j → i = j) :
    ClosedUnderCovers Bool (Alt fun j => Upper (Atom fun v _ => K v j)) := by
  apply (common_upper_iff _).mpr
  intro r test
  obtain ⟨x,p⟩ := r.live
  obtain ⟨j,u⟩ := test (fun _ => x) (fun _ => p)
  refine ⟨j,?_⟩
  intro y m
  obtain ⟨k,h⟩ := test (fun b => cond b x y) (by intro b; cases b; exact m; exact p)
  have eq := unique x.1 j k (u true) (h true)
  subst k; exact h false

/-- Any one-antecedent intermediate for this goal forces one bound
for *all* calls. Conversely a fixed bound and a union-closed remaining
obligation always allow such a cut. Nonempty J covers a vacuous input. -/
theorem uniform_bound_cut_iff [Nonempty J] {f : Comp Loc}
    (B : J → Value Loc → HProp Loc) (q : Fusion Q ⊢ᶜ Q) :
    (∃ M, ClosedUnderCovers Unit M ∧ Triple P f M ∧
      Triple M g (Both Q (Alt fun j => Upper (Atom (B j))))) ↔
    ∃ j, HasCut P f g (Both Q (Upper (Atom (B j)))) := by
  constructor
  · rintro ⟨M,c,u,v⟩
    have uniform : ∃ j, Reach M g ⊢ᶜ Upper (Atom (B j)) := by
      let R := {r // Reach M g r}
      by_cases ne : Nonempty R
      · letI : Nonempty R := ne
        let s : R → Cap Loc := fun i => i.val
        have h : Reach M g (Group.merge s) :=
          reach_fusion (closed_unit_iff.mp c) ⟨R,ne,s,rfl,fun i => i.property⟩
        obtain ⟨j,w⟩ := (reach_le v h).2
        exact ⟨j,fun r m => upper_atom.mpr fun _ e => upper_atom.mp w ⟨⟨r,m⟩,e⟩⟩
      · obtain ⟨j⟩ := ‹Nonempty J›
        exact ⟨j,fun r m => False.elim (ne ⟨⟨r,m⟩⟩)⟩
    obtain ⟨j,b⟩ := uniform
    exact ⟨j,M,u,triple_iff_reach.mpr
      ⟨v.weaken (fun _ _ => trivial),fun _ m => ⟨(reach_le v m).1,b m⟩⟩⟩
  · rintro ⟨j,t⟩
    have a : ClosedUnderCovers Unit (Upper (Atom (B j))) :=
      closed_unit_iff.mpr (by rw [fusion_upper_atom]; exact fun _ m => m)
    refine ⟨_,((closed_unit_iff.mpr q).both a).wp g,cut_iff_wp.mp t,?_⟩
    exact triple_iff_wp.mpr (fun _ m => Triple.weaken m (fun _ h => ⟨h.1,j,h.2⟩))

end
end CSL
