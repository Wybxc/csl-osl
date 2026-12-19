import CSL.Contracts

/-! A converse to product framing. Test the empty frame together with
one cell. Changing the content of this cell distinguishes its presence
in a framed result from a cell contributed by the local computation. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {c : Comp Loc}
  {p : Loc} {b : Bool} {s u v w : Cap Loc} {X Y : Collect Loc}

/-- The two heaps of one test. Each test has a fixed Boolean content. -/
def marker (p : Loc) (b : Bool) : Group (Heap Loc) :=
  (Group.one Heap.emp).union (Group.one (Heap.cell p (.bool b)))

private theorem on_union (x : Sees X s) (y : Sees Y u)
    (a : Sees (extend c X) v) (d : Sees (extend c Y) w)
    (t : Triple P c Q) (h : P (s.union u)) : Q (v.union w) := by
  let Z : Collect Loc := fun α z => X α z ∨ Y α z
  have z : Sees Z (s.union u) := by
    constructor
    · rintro ⟨α,k|k⟩
      · exact x.safe ⟨α,k⟩
      · exact y.safe ⟨α,k⟩
    · intro r; change (∃ α, X α (some r) ∨ Y α (some r)) ↔ s.has r ∨ u.has r
      rw [exists_or]; exact or_congr (x.mem r) (y.mem r)
  obtain ⟨r,k,m⟩ := t.run z h
  have eq : r = v.union w := by
    apply Group.ext; intro q
    change r.has q ↔ v.has q ∨ w.has q
    rw [exit_iff k,exit_iff a,exit_iff d]
    constructor
    · rintro ⟨α,x,j|j,l⟩
      · exact .inl ⟨α,x,j,l⟩
      · exact .inr ⟨α,x,j,l⟩
    · rintro (⟨α,x,j,l⟩|⟨α,x,j,l⟩)
      · exact ⟨α,x,.inl j,l⟩
      · exact ⟨α,x,.inr j,l⟩
  exact eq ▸ m

private theorem cross_mark (clear : ∀ x, s.has x → x.2.get p = none) :
    Cross s (marker p b) := by
  rintro x f hx (rfl|rfl)
  · exact Heap.disj_emp _
  · exact (Heap.disj_emp x.2).symm.put (clear x hx) _ |>.symm

private theorem tensor_mark (s : Cap Loc) (p : Loc) (b : Bool) :
    tensor s (marker p b) =
      s.union (s.image (fun x => attach x (Heap.cell p (.bool b)))) := by
  apply Group.ext; intro y
  constructor
  · rintro ⟨x,f,hx,(rfl|rfl),rfl⟩
    · exact .inl (by simpa [attach])
    · exact .inr ⟨x,hx,rfl⟩
  · rintro (h|⟨x,hx,rfl⟩)
    · exact ⟨y,Heap.emp,h,.inl rfl,by simp [attach]⟩
    · exact ⟨x,_,hx,.inr rfl,rfl⟩

private theorem mark_at {x : Row Loc} (d : x.2.disj (Heap.cell p (.bool b))) :
    (attach x (Heap.cell p (.bool b))).2.get p = some (.bool b) := by
  rw [attach,Heap.join_comm d]
  exact Heap.join_owned (Heap.get_cell ..)

private theorem empty_at {x : Row Loc} (d : Cross s (marker p b)) (h : s.has x) :
    x.2.get p = none :=
  (d h (f := Heap.cell p (.bool b)) (.inr rfl) p).resolve_right (by simp)

/-- A complete product allows only two observations at the test address. -/
private theorem mark_cases (d : Cross s (marker p b)) {x : Row Loc}
    (h : (tensor s (marker p b)).has x) :
    x.2.get p = none ∨ x.2.get p = some (.bool b) := by
  rw [tensor_mark] at h
  rcases h with a | ⟨y,a,rfl⟩
  · exact .inl (empty_at d a)
  · exact .inr (mark_at (d a (.inr rfl)))

/-- The marked input and its complete output are chosen once. Only
the allocator indexing of the unmarked input will subsequently change. -/
private theorem fixed_column (t : Triple P c Q) (hc : Prog c) (hs : P s)
    (clear : ∀ x, s.has x → x.2.get p = none)
    (test : Triple (Sep P (· = marker p b)) c (Sep (fun _ => True) (· = marker p b))) :
    ∃ w : Cap Loc, (∀ y, w.has y → y.2.get p = some (.bool b)) ∧
      ∀ {X : Collect Loc} {v : Cap Loc}, Sees X s → Sees (extend c X) v →
        ∃ u, Cross u (marker p b) ∧ v.union w = tensor u (marker p b) := by
  let f := Heap.cell p (Value.bool b)
  let marked := s.image (fun x => attach x f)
  have d : Cross s (marker p b) := cross_mark clear
  have pre : Resource (· = f) P marked :=
    resource_fixed.mpr ⟨s,hs,fun _ h => d h (.inr rfl),rfl⟩
  obtain ⟨w,g,r⟩ := (t.frame hc (· = f)).run (spread_sees marked) pre
  refine ⟨w,?_,?_⟩
  · obtain ⟨_,_,good,eq⟩ := resource_fixed.mp r
    rw [eq]
    rintro _ ⟨x,h,rfl⟩
    exact mark_at (good h)
  · intro X v hx hv
    obtain ⟨u,T,k,e,_,m⟩ := on_union hx (spread_sees marked) hv g test
      ⟨s,marker p b,d,(tensor_mark s p b).symm,hs,rfl⟩
    change T = marker p b at m; subst T
    exact ⟨u,k,e⟩

private theorem remove_mark {x : Row Loc} (e : x.2.get p = none) :
    ((attach x (Heap.cell p (.bool b))).2.put p none) = x.2 := by
  have d := (Heap.emp_disj x.2).put e (some (.bool b))
  change (x.2.join (Heap.cell p (.bool b))).put p none = _
  rw [Heap.cell,Heap.join_comm d.symm,Heap.put_join e,Heap.put_put,Heap.put_same (Heap.get_emp p),
    Heap.emp_join]

/-- Read the unmarked results from the marked column once their
observations at the test address have been separated. -/
private theorem read_mark
    (clear : ∀ y, v.has y → y.2.get p = none)
    (marked : ∀ y, w.has y → y.2.get p = some (.bool b))
    (d : Cross u (marker p b)) (e : v.union w = tensor u (marker p b))
    (y : Row Loc) :
    v.has y ↔ y.2.get p = none ∧ w.has (attach y (Heap.cell p (.bool b))) := by
  rw [tensor_mark] at e
  have law (z : Row Loc) : v.has z ∨ w.has z ↔
      u.has z ∨ ∃ x, u.has x ∧ z = attach x (Heap.cell p (.bool b)) :=
    iff_of_eq (congrArg (fun r => r.has z) e)
  have mismatch (x) (h : u.has x) :
      (attach x (Heap.cell p (.bool b))).2.get p = some (.bool b) := mark_at (d h (.inr rfl))
  constructor
  · intro h
    have ok := clear y h
    refine ⟨ok,?_⟩
    rcases (law y).mp (.inl h) with k|⟨x,hx,rfl⟩
    · exact ((law _).mpr (.inr ⟨y,k,rfl⟩)).resolve_left (fun a =>
        by have bad := (clear _ a).symm.trans (mismatch y k); contradiction)
    · rw [mismatch x hx] at ok; contradiction
  · rintro ⟨ok,h⟩
    have m := marked _ h
    rcases (law _).mp (.inr h) with a|⟨x,hx,k⟩
    · rw [empty_at d a] at m; contradiction
    · have same : y = x := by
        have value := congrArg Prod.fst k
        refine Prod.ext value ?_
        have l := congrArg (fun z : Row Loc => z.2.put p none) k
        exact (remove_mark (b := b) ok).symm.trans (l.trans (remove_mark (empty_at d hx)))
      subst x
      exact ((law _).mpr (.inl hx)).resolve_right (fun u =>
        by have bad := ok.symm.trans (marked _ u); contradiction)

/-- A single shared vacancy and the two tests there suffice at this
input group. The test postconditions need no functional information. -/
theorem Triple.atom_post_of_markers (t : Triple P c Q) (hc : Prog c) (hs : P s)
    (clear : ∀ x, s.has x → x.2.get p = none)
    (test : ∀ b, Triple (Sep P (· = marker p b)) c (Sep (fun _ => True) (· = marker p b))) :
    ∃ u : Cap Loc, Triple (Atom (Function.curry s.has)) c (Atom (Function.curry u.has)) := by
  obtain ⟨w,hw,k⟩ := fixed_column t hc hs clear (test false)
  obtain ⟨_,_,l⟩ := fixed_column t hc hs clear (test true)
  have readout {Y : Collect Loc} {v : Cap Loc} (h : Sees Y s) (g : Sees (extend c Y) v) (y) :
      v.has y ↔ y.2.get p = none ∧ w.has (attach y (Heap.cell p (.bool false))) := by
    obtain ⟨u,d,e⟩ := k h g
    obtain ⟨u',d',e'⟩ := l h g
    refine read_mark ?_ hw d e y
    intro x hx
    have a := mark_cases d (x := x) (by rw [← e]; exact .inl hx)
    have b := mark_cases d' (x := x) (by rw [← e']; exact .inl hx)
    rcases a with a|a
    · exact a
    rcases b with b|b
    · exact b
    simp [a] at b
  obtain ⟨u,h,_⟩ := t.run (spread_sees s) hs
  refine ⟨u,?_⟩
  rintro X ⟨r,g,m⟩
  have eq := atom_has.mp m; subst r
  obtain ⟨v,k,_⟩ := t.run g hs
  exact ⟨v,k,atom_has.mpr (Group.ext fun y =>
    (readout g k y).trans (readout (spread_sees s) h y).symm)⟩

private theorem empty_tensor {T : Group (Heap Loc)} (e : ∀ f, T.has f → f = Heap.emp)
    (s : Cap Loc) : tensor s T = s := by
  obtain ⟨f,h⟩ := T.live
  apply Group.ext; intro y
  constructor
  · rintro ⟨x,g,k,m,rfl⟩
    simpa [attach,e g m]
  · exact fun m => ⟨y,f,m,h,by simp [attach,e f h]⟩

/-- The singleton empty background is neutral for the full product. -/
theorem sep_empty (P : Ctx Loc) : Sep P (· = Group.one Heap.emp) = P := by
  have unit (s : Cap Loc) : tensor s (Group.one Heap.emp) = s :=
    empty_tensor (fun _ h => h) _
  funext r
  apply propext
  constructor
  · rintro ⟨s,T,_,e,p,rfl⟩
    rw [e,unit]
    exact p
  · intro p
    exact ⟨r,_,by rintro x _ _ rfl; exact Heap.disj_emp _,(unit _).symm,p,rfl⟩

/-- Full framing for an existing functional triple is equivalent to a
complete Atom contract per visible input with any shared vacancy. On an
input with no such location, every compatible frame is the empty heap. -/
theorem Triple.independent_iff_atom_post (t : Triple P c Q) (hc : Prog c) :
    (∀ R, Triple (Sep P R) c (Sep Q R)) ↔
      ∀ s : Cap Loc, P s → (∃ p, ∀ x, s.has x → x.2.get p = none) →
        ∃ u : Cap Loc, Triple (Atom (Function.curry s.has)) c (Atom (Function.curry u.has)) := by
  constructor
  · rintro all s hs ⟨p,clear⟩
    apply t.atom_post_of_markers hc hs clear
    intro b
    apply (all _).weaken
    rintro _ ⟨v,T,d,e,_,r⟩
    exact ⟨v,T,d,e,trivial,r⟩
  · rintro give R X ⟨_,h,s,T,d,rfl,hs,g⟩
    by_cases spare : ∃ p, ∀ x, s.has x → x.2.get p = none
    · obtain ⟨u,a⟩ := give s hs spare
      have base : Triple (Atom (Function.curry s.has)) c Q :=
        t.strengthen (fun _ m => (atom_has.mp m).symm ▸ hs)
      have ax := base.independent_with hc a
        (fun _ _ x y _ => (atom_has.mp x.2).trans (atom_has.mp y.2).symm) R
      exact ax.run h ⟨s,T,d,rfl,atom_has.mpr rfl,g⟩
    · have e (f) (m : T.has f) : f = Heap.emp := by
        apply Heap.ext; intro p
        by_cases b : f.get p = none
        · exact b
        · exact (spare ⟨p,fun _ a => (d a m p).resolve_right b⟩).elim
      rw [empty_tensor e] at h
      obtain ⟨v,k,q⟩ := t.run h hs
      refine ⟨v,k,v,T,?_,(empty_tensor e v).symm,q,g⟩
      intro x f _ m; rw [e f m]; exact Heap.disj_emp _

/-- Two background tests per location characterize the universal rule.
Only the unframed triple needs to specify the functional postcondition. -/
theorem Triple.independent_iff_markers (t : Triple P c Q) (hc : Prog c) :
    (∀ R, Triple (Sep P R) c (Sep Q R)) ↔
      ∀ p b, Triple (Sep P (· = marker p b)) c (Sep (fun _ => True) (· = marker p b)) := by
  constructor
  · intro all p b
    apply (all _).weaken
    rintro _ ⟨v,T,d,e,_,r⟩
    exact ⟨v,T,d,e,trivial,r⟩
  · intro tests
    apply (t.independent_iff_atom_post hc).mpr
    rintro s hs ⟨p,clear⟩
    exact t.atom_post_of_markers hc hs clear (tests p)

/-- Clients may instead use ordinary auxiliary contracts. The cover
only has to include groups that can be framed by a nonempty heap. -/
theorem Triple.independent_iff_cover (t : Triple P c Q) (hc : Prog c) :
    (∀ R, Triple (Sep P R) c (Sep Q R)) ↔
      ∀ s : Cap Loc, P s → (∃ p, ∀ x, s.has x → x.2.get p = none) →
        ∃ W D, W s ∧ Triple W c D ∧ Tight (Both Q D) := by
  rw [t.independent_iff_atom_post hc]
  exact forall_congr' fun _ => forall_congr' fun h => forall_congr' fun _ =>
    t.atom_post_iff h

end
end CSL
