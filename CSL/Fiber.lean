import CSL.Frame
import CSL.Rules

/-! Holding on to a *single* exit table lets us compare the result for the
entire background with any nonempty subfamily. No uniqueness of splitting. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {I : Type} {c : Comp Loc}
  {P Q D : Ctx Loc} {R : HCtx Loc} {T S : Group (Heap Loc)}
  {r u : Cap Loc} {Z : Table Loc}

def Tight {A : Type} (Q : Group A → Prop) := ∀ ⦃s u⦄, Q s → Q u → s ≤ u → s = u

theorem tight_atom (φ : Value Loc → HProp Loc) : Tight (Atom φ) := by
  intro s t h g _
  exact Group.ext fun x => (h x).trans (g x).symm

/-- A lower implementation already delivers a tight contract. Extra
behaviors are harmless when an upper implementation stays in its upper
closure. This is Bounds with the same precondition on both sides. -/
theorem Triple.between {f g : Comp Loc} (lo : Triple P f Q) (hi : Triple P g (Upper Q))
    (down : Below f c) (up : Below c g) (tight : Tight Q) :
    Triple P c Q := by
  apply (hi.bounds_of_below lo up down).consequence
  · exact fun r h => ⟨⟨r,Group.incl_refl _,h⟩,r,Group.incl_refl _,h⟩
  · rintro r ⟨⟨_,le,s,k,hs⟩,u,m,hu⟩
    have sub := Group.incl_trans le k
    have eq := tight hu hs (Group.incl_trans m sub)
    subst s
    exact (Group.eq_of_incl m sub) ▸ hu

/-- Every selected nonempty set of backgrounds has a complete projected
result satisfying Q. In particular all columns share one explanation. -/
structure Columns (Q : Ctx Loc) (T : Group (Heap Loc)) (Z : Table Loc)
    (r u : Cap Loc) : Prop where
  split : Splits T.has Z r u
  total : Q u
  part : ∀ S : Group (Heap Loc), S ≤ T →
    ∃ v : Cap Loc, Q v ∧ ∀ y, v.has y ↔ ∃ f, S.has f ∧ Z y f

theorem Triple.columns (t : Triple P c Q) (hc : Prog c) (T : Group (Heap Loc)) :
    Triple (Sep P (· = T)) c (fun r => ∃ Z u, Columns Q T Z r u) := by
  rintro X ⟨r,h,s,T',d,e,p,g⟩
  change T' = T at g
  subst T'; subst r
  let A (W : Group (Heap Loc)) : Table Loc := fun x f => s.has x ∧ W.has f
  have localIn (W : Group (Heap Loc)) (sub : W ≤ T) : Sees (descend X (A W)) s := by
    constructor
    · rintro ⟨_,_,_,_,_,_,_,bad⟩; contradiction
    · intro x; constructor
      · rintro ⟨b,hb⟩
        obtain ⟨_,_,z,_,_⟩ := (descend_mem ..).mp hb
        exact z.1
      · intro hx
        obtain ⟨f,hf⟩ := W.live
        obtain ⟨a,ha⟩ := origin h ⟨x,f,hx,sub hf,rfl⟩
        exact ⟨a.down f,(descend_mem ..).mpr ⟨a,f,⟨hx,hf⟩,ha,rfl⟩⟩
  obtain ⟨u,hu,q⟩ := t.run (localIn T (Group.incl_refl T)) p
  obtain ⟨out,ho,w⟩ := frame_table hc h (tensor_splits d) hu
  refine ⟨out,ho,exits c X (A T),u,w,q,?_⟩
  intro S sub
  obtain ⟨v,hv,b⟩ := t.run (localIn S sub) p
  refine ⟨v,b,fun y => ?_⟩
  rw [part_exits hv]
  constructor
  · rintro ⟨f,a,x,⟨hx,hf⟩,b,z⟩
    exact ⟨f,hf,a,x,⟨hx,sub hf⟩,b,z⟩
  · rintro ⟨f,hf,a,x,⟨hx,_⟩,b,z⟩
    exact ⟨f,a,x,⟨hx,hf⟩,b,z⟩

/-- The basic fiberwise rule needs only existing public rules. The family
can overlap. No readback test is implicit in the conclusion. -/
theorem Triple.fiberwise [Nonempty I] (t : Triple P c Q) (hc : Prog c)
    (B : I → Group (Heap Loc)) :
    Triple (Sep P (· = Group.merge B)) c
      (SumOf (fun i => Resource (B i).has Q)) := by
  refine (Triple.sumOf (A := fun i => Resource (B i).has P)
    (fun i => t.frame hc (B i).has)).strengthen ?_
  rintro r ⟨s,S,d,e,hp,g⟩
  change S = Group.merge B at g
  subst S; subst r
  refine ⟨fun i => tensor s (B i),?_,fun i =>
    ⟨s,_,tensor_splits (fun _ _ hx hf => d hx ⟨i,hf⟩),hp⟩⟩
  apply Group.ext; intro z
  constructor
  · rintro ⟨x,f,hx,⟨i,hf⟩,rfl⟩
    exact ⟨i,x,f,hx,hf,rfl⟩
  · rintro ⟨i,x,f,hx,hf,rfl⟩
    exact ⟨x,f,hx,⟨i,hf⟩,rfl⟩

/-- A test must recognize the intended background on all permitted
attachments, not merely on one witness for one execution. -/
def Reads (Q : Ctx Loc) (T S : Group (Heap Loc)) (test : Value Loc → HProp Loc) :=
  ∀ ⦃v : Cap Loc⦄, Q v → ∀ ⦃y f⦄, v.has y → T.has f → y.2.disj f →
    (row test (attach y f) ↔ S.has f)

theorem Columns.readback (m : Columns Q T Z r u) (sub : S ≤ T)
    {test : Value Loc → HProp Loc} (a : Reads Q T S test) :
    Both (Lower (Upper (Atom test))) (Cond test (Resource S.has Q)) r := by
  obtain ⟨v,q,h⟩ := m.part S sub
  have readAt (y f) (b : Z y f) :=
    a m.total ((m.split.part y).mpr ⟨f,b⟩) (m.split.legal b).2 (m.split.legal b).1
  constructor
  · obtain ⟨y,hy⟩ := v.live
    obtain ⟨f,hf,b⟩ := (h y).mp hy
    exact lower_upper_atom.mpr ⟨_,(m.split.whole _).mpr ⟨y,f,b,rfl⟩,(readAt y f b).mpr hf⟩
  · intro s e
    refine ⟨v,fun y f => S.has f ∧ Z y f,⟨?_,?_,h⟩,q⟩
    · exact fun _ _ b => ⟨(m.split.legal b.2).1,b.1⟩
    · intro z; rw [e z,m.split.whole]
      constructor
      · rintro ⟨⟨y,f,b,rfl⟩,l⟩
        exact ⟨y,f,⟨(readAt y f b).mp l,b⟩,rfl⟩
      · rintro ⟨y,f,⟨hf,b⟩,rfl⟩
        exact ⟨⟨y,f,b,rfl⟩,(readAt y f b).mpr hf⟩

theorem Triple.readFiber (t : Triple P c Q) (hc : Prog c) (sub : S ≤ T)
    {test : Value Loc → HProp Loc} (a : Reads Q T S test) :
    Triple (Sep P (· = T)) c (Both (Lower (Upper (Atom test))) (Cond test (Resource S.has Q))) := by
  apply (t.columns hc T).weaken
  rintro _ ⟨_,_,m⟩
  exact m.readback sub a

theorem Columns.one (m : Columns Q T Z r u) {f : Heap Loc} (hf : T.has f) :
    ∃ v : Cap Loc, Q v ∧ v ≤ u ∧ ∀ y, v.has y ↔ Z y f := by
  obtain ⟨v,q,h⟩ := m.part (Group.one f) (by rintro _ rfl; exact hf)
  have e (y) : v.has y ↔ Z y f := by simpa [Group.one] using h y
  exact ⟨v,q,fun y hy => (m.split.part _).mpr ⟨f,(e y).mp hy⟩,e⟩

/-- A common subresult satisfying D suffices. The witness can depend on
the whole output group but must work simultaneously for the relevant columns. -/
theorem Columns.common (m : Columns Q T Z r u) (g : R T)
    (shared : ∃ w : Cap Loc, D w ∧ ∀ ⦃y f⦄, w.has y → T.has f → Z y f) :
    Lower (Sep D R) r := by
  obtain ⟨w,h,b⟩ := shared
  refine ⟨tensor w T,?_,w,T,fun _ _ x f => (m.split.legal (b x f)).1,rfl,h,g⟩
  rintro _ ⟨y,f,hy,hf,rfl⟩
  exact (m.split.whole _).mpr ⟨y,f,b hy hf,rfl⟩

/-- A contract-level sufficient condition: a witness in the total group
which survives in every Q-subgroup. This does not assume finite backgrounds. -/
theorem Triple.common (t : Triple P c Q) (hc : Prog c)
    (shared : ∀ u, Q u → ∃ w : Cap Loc, D w ∧ ∀ v, Q v → v ≤ u → w ≤ v) (R : HCtx Loc) :
    Triple (Sep P R) c (Lower (Sep D R)) := by
  rintro X ⟨r,hr,s,T,d,e,p,g⟩
  obtain ⟨o,ho,Z,u,m⟩ := (t.columns hc T).run hr ⟨s,T,d,e,p,rfl⟩
  obtain ⟨w,hw,b⟩ := shared u m.total
  refine ⟨o,ho,m.common g ⟨w,hw,?_⟩⟩
  intro y f hy hf
  obtain ⟨v,q,l,h⟩ := m.one hf
  exact (h y).mp (b v q l hy)

theorem Columns.independent (m : Columns Q T Z r u) (tight : Tight Q)
    (g : R T) : Sep Q R r := by
  have all (y f) (hy : u.has y) (hf : T.has f) : Z y f := by
    obtain ⟨v,q,l,h⟩ := m.one hf
    have e := tight q m.total l
    subst v
    exact (h y).mp hy
  refine ⟨u,T,fun y f hy hf => (m.split.legal (all y f hy hf)).1,?_,m.total,g⟩
  apply Group.ext; intro z; rw [m.split.whole]
  constructor
  · rintro ⟨y,f,b,rfl⟩
    exact ⟨y,f,(m.split.part _).mpr ⟨f,b⟩,(m.split.legal b).2,rfl⟩
  · rintro ⟨y,f,hy,hf,rfl⟩
    exact ⟨y,f,all y f hy hf,rfl⟩

theorem Triple.independent (t : Triple P c Q) (hc : Prog c)
    (tight : Tight Q) (R : HCtx Loc) : Triple (Sep P R) c (Sep Q R) := by
  rintro X ⟨r,hr,s,T,d,e,p,g⟩
  obtain ⟨o,ho,_,_,m⟩ := (t.columns hc T).run hr ⟨s,T,d,e,p,rfl⟩
  exact ⟨o,ho,m.independent tight g⟩

end
end CSL
