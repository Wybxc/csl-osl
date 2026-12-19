import CSL.CommandLocal
import CSL.Bind
import CSL.Fiber
import CSL.Blind

/-! Resource action and independent separation on heap groups.
The unit bridge is used only to transport existing frame proofs.
All equalities below preserve membership in each allocator component. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q D : HCtx Loc} {c : Cmd Loc}
  {s r : Group (Heap Loc)} {F : HProp Loc}

/-- Each whole heap has an explanation, and every local heap occurs.
The frame may depend on the local heap. -/
def Resource (F : HProp Loc) (P : HCtx Loc) : HCtx Loc := fun r =>
  ∃ s, P s ∧ (∀ h, r.has h → hsep s.has F h) ∧
    ∀ h, s.has h → ∃ f, h.disj f ∧ F f ∧ r.has (h.join f)

/-- The same separating conjunction now has to cover all combinations.
Ordinary separation alone does not say that all pairs are disjoint. -/
def Sep (P R : HCtx Loc) : HCtx Loc := fun r =>
  ∃ s t, P s ∧ R t ∧ (∀ h, s.has h → ∀ f, t.has f → h.disj f) ∧
    ∀ g, r.has g ↔ hsep s.has t.has g

theorem sep_comm (P Q : HCtx Loc) : Sep P Q = Sep Q P := by
  have exchange (A B : HCtx Loc) : Sep A B ⊢ᶜ Sep B A := by
    rintro u ⟨s,t,m,n,d,full⟩
    refine ⟨t,s,n,m,fun g i h j => (d h j g i).symm,?_⟩
    intro g
    rw [hsep_comm]
    exact full g
  exact funext fun _ => propext ⟨fun m => exchange P Q m,fun m => exchange Q P m⟩

private def rows (s : Group (Heap Loc)) : Cap Loc :=
  ⟨fun x => x.1 = .unit ∧ s.has x.2, by
    obtain ⟨h,m⟩ := s.live
    exact ⟨(.unit,h),rfl,m⟩⟩

private theorem project_rows (s : Group (Heap Loc)) : (rows s).image Prod.snd = s := by
  apply Group.ext
  intro h
  exact ⟨by rintro ⟨_,⟨_,m⟩,rfl⟩; exact m, fun m => ⟨(.unit,h),⟨rfl,m⟩,rfl⟩⟩

private theorem rows_project {u : Cap Loc} (ok : ∀ x, u.has x → x.1 = .unit) :
    rows (u.image Prod.snd) = u := by
  apply Group.ext
  intro x
  constructor
  · rintro ⟨e,y,m,g⟩
    rw [show x = y from Prod.ext (e.trans (ok y m).symm) g]
    exact m
  · exact fun m => ⟨ok x m,x,m,rfl⟩

private theorem unit_rows (P : HCtx Loc) (s : Group (Heap Loc)) :
    CSL.Sep (UnitAtom emp) P (rows s) ↔ P s := by
  rw [unit_sep,project_rows]
  exact ⟨And.left,fun m => ⟨m,fun _ a => a.1⟩⟩

private def pack (X : Collect Loc (Heap Loc)) : Collect Loc :=
  fun a => X a >>= fun h => pure (.unit,h)

private theorem packed_fault (X : Collect Loc (Heap Loc)) (a : Allocator Loc) :
    pack X a none ↔ X a none := by simp [pack]

private theorem packed_some (X : Collect Loc (Heap Loc)) (a : Allocator Loc) (x : Row Loc) :
    pack X a (some x) ↔ x.1 = .unit ∧ X a (some x.2) := by
  unfold pack
  rw [Outcome.normal]
  constructor
  · rintro ⟨h,m,d⟩
    change some x = some (Value.unit,h) at d
    cases Option.some.inj d
    exact ⟨rfl,m⟩
  · rintro ⟨v,m⟩
    exact ⟨_,m,congrArg some (Prod.ext v rfl)⟩

private theorem pack_seq (X : Collect Loc (Heap Loc)) (c : Cmd Loc) :
    extend (lift c) (pack X) = pack (extend c X) := by
  funext a
  simp only [pack,extend_apply,lift,bind_assoc,pure_bind]
  rfl

private theorem sat_pack (X : Collect Loc (Heap Loc)) (A : Ctx Loc) :
    Sat (observe (pack X)) A ↔ Sat (observe X) (fun r => A (rows r)) := by
  constructor
  · rintro ⟨u,b,w⟩
    have ok (x) (m : u.has x) : x.1 = .unit := by
      obtain ⟨a,t⟩ := origin b m
      exact ((packed_some ..).mp t).1
    refine ⟨u.image Prod.snd,⟨?_,?_⟩,by simpa only [rows_project ok] using w⟩
    · rintro ⟨a,m⟩
      exact b.safe ⟨a,(packed_fault ..).mpr m⟩
    · intro h
      constructor
      · rintro ⟨a,m⟩
        exact ⟨(.unit,h),seen b ((packed_some ..).mpr ⟨rfl,m⟩),rfl⟩
      · rintro ⟨x,m,rfl⟩
        obtain ⟨a,t⟩ := origin b m
        exact ⟨a,((packed_some ..).mp t).2⟩
  · rintro ⟨s,b,w⟩
    refine ⟨rows s,⟨?_,?_⟩,w⟩
    · rintro ⟨a,m⟩
      exact b.safe ⟨a,(packed_fault ..).mp m⟩
    · intro x
      simp only [observe,packed_some,rows,exists_and_left,← b.mem]

/-- Transfer an arbitrary heap-group contract in either direction.
No per-heap progress assumption and no choice of a new policy. -/
theorem lift_triple :
    Triple P c Q ↔ Triple (CSL.Sep (UnitAtom emp) P) (lift c) (CSL.Sep (UnitAtom emp) Q) := by
  constructor
  · intro t Y m
    obtain ⟨r,b,w⟩ := m
    have ok := ((unit_sep P r).mp w).2
    let X : Collect Loc (Heap Loc) := fun a z => Y a (z.map fun h => (.unit,h))
    have eq : Y = pack X := by
      funext a z
      apply propext
      cases z with
      | none => exact (packed_fault X a).symm
      | some x =>
        rw [packed_some]
        constructor
        · intro m
          have v := ok x (seen b m)
          exact ⟨v,by change Y a (some (.unit,x.2)); rw [← v]; exact m⟩
        · rintro ⟨v,u⟩
          rw [show x = (.unit,x.2) from Prod.ext v rfl]
          exact u
    rw [eq,pack_seq,sat_pack]
    have v : Sat (observe (pack X)) (CSL.Sep (UnitAtom emp) P) :=
      eq ▸ (show Sat (observe Y) _ from ⟨r,b,w⟩)
    rw [sat_pack] at v
    simpa only [unit_rows] using t X (by simpa only [unit_rows] using v)
  · intro t X m
    have v := t (pack X)
    rw [pack_seq,sat_pack,sat_pack] at v
    simp only [unit_rows] at v
    exact v m


private theorem unroll {u : Cap Loc} (t : CSL.Sep (UnitAtom emp) P u) :
    ∃ s, u = rows s ∧ P s := by
  obtain ⟨m,g⟩ := (unit_sep _ _).mp t
  exact ⟨_,(rows_project g).symm,m⟩

private theorem on_heaps {A B : Ctx Loc} (t : Triple A (lift c) B) :
    Triple (fun s => A (rows s)) c (fun s => B (rows s)) := by
  intro X m
  have v := t (pack X)
  rw [pack_seq,sat_pack,sat_pack] at v
  exact v m

/-- The two cover conditions recover a full split table by keeping
every compatible explanation of an actual output. -/
private theorem resource_rows (F : HProp Loc) (P : HCtx Loc) (s : Group (Heap Loc)) :
    CSL.Resource F (CSL.Sep (UnitAtom emp) P) (rows s) ↔ Resource F P s := by
  constructor
  · rintro ⟨u,Z,d,p⟩
    obtain ⟨l,rfl,m⟩ := unroll p
    refine ⟨l,m,?_,?_⟩
    · intro g a
      obtain ⟨x,f,z,e⟩ := (d.whole (.unit,g)).mp ⟨rfl,a⟩
      exact ⟨x.2,f,(d.legal z).1,congrArg Prod.snd e,
        ((d.part x).mpr ⟨_,z⟩).2,(d.legal z).2⟩
    · intro h a
      obtain ⟨f,z⟩ := (d.part (.unit,h)).mp ⟨rfl,a⟩
      exact ⟨f,(d.legal z).1,(d.legal z).2,((d.whole _).mpr ⟨_,_,z,rfl⟩).2⟩
  · rintro ⟨l,m,whole,part⟩
    let Z : Table Loc := fun x f => (rows l).has x ∧ x.2.disj f ∧ F f ∧ s.has (x.2.join f)
    refine ⟨rows l,Z,⟨fun _ _ u => ⟨u.2.1,u.2.2.1⟩,?_,?_⟩,(unit_rows _ _).mpr m⟩
    · intro x
      constructor
      · rintro ⟨v,b⟩
        obtain ⟨h,f,d,e,a,w⟩ := whole _ b
        exact ⟨(.unit,h),f,⟨⟨rfl,a⟩,d,w,e ▸ b⟩,Prod.ext v e⟩
      · rintro ⟨_,_,z,rfl⟩
        exact ⟨z.1.1,z.2.2.2⟩
    · intro x
      constructor
      · intro a
        obtain ⟨f,d,g,w⟩ := part _ a.2
        exact ⟨f,a,d,g,w⟩
      · rintro ⟨_,z⟩
        exact z.1

private theorem sep_rows (P R : HCtx Loc) (s : Group (Heap Loc)) :
    CSL.Sep (CSL.Sep (UnitAtom emp) P) R (rows s) ↔ Sep P R s := by
  constructor
  · rintro ⟨u,t,d,e,p,w⟩
    obtain ⟨l,rfl,m⟩ := unroll p
    refine ⟨l,t,m,w,fun h b f a => d (x := (.unit,h)) ⟨rfl,b⟩ a,?_⟩
    intro g
    have a : s.has g ↔ (rows s).has (.unit,g) := ⟨fun b => ⟨rfl,b⟩,And.right⟩
    rw [a,e]
    constructor
    · rintro ⟨x,f,b,c,j⟩
      exact ⟨_,_,d b c,congrArg Prod.snd j,b.2,c⟩
    · rintro ⟨h,f,_,rfl,b,c⟩
      exact ⟨(.unit,h),f,⟨rfl,b⟩,c,rfl⟩
  · rintro ⟨l,t,m,w,d,e⟩
    refine ⟨rows l,t,fun x f b c => d _ b.2 _ c,?_,(unit_rows _ _).mpr m,w⟩
    apply Group.ext
    intro x
    constructor
    · rintro ⟨v,b⟩
      obtain ⟨h,f,_,g,a,y⟩ := (e _).mp b
      exact ⟨(.unit,h),f,⟨rfl,a⟩,y,Prod.ext v g⟩
    · rintro ⟨_,_,b,c,rfl⟩
      exact ⟨b.1,(e _).mpr ⟨_,_,d _ b.2 _ c,rfl,b.2,c⟩⟩

private theorem lower_rows (A : Ctx Loc) (s : Group (Heap Loc)) :
    Lower A (rows s) ↔ Lower (fun t => A (rows t)) s := by
  constructor
  · rintro ⟨u,d,g⟩
    have ok : ∀ x, u.has x → x.1 = .unit := fun _ m => (d m).1
    refine ⟨u.image Prod.snd,?_,by simpa only [rows_project ok] using g⟩
    rintro _ ⟨x,m,rfl⟩
    exact (d m).2
  · rintro ⟨t,d,g⟩
    exact ⟨rows t,fun _ b => ⟨b.1,d b.2⟩,g⟩

theorem frame (t : Triple P c Q) (hc : Program c) (F : HProp Loc) :
    Triple (Resource F P) c (Resource F Q) := by
  simpa only [resource_rows] using on_heaps ((lift_triple.mp t).frame hc.prog F)

theorem independent (t : Triple P c Q) (hc : Program c) (tight : Tight Q) (R : HCtx Loc) :
    Triple (Sep P R) c (Sep Q R) := by
  have u : Tight (CSL.Sep (UnitAtom emp) Q) := by
    intro x y m b l
    obtain ⟨v,rfl,h⟩ := unroll m
    obtain ⟨w,rfl,g⟩ := unroll b
    exact congrArg rows (tight h g (fun p a => (l (x := (.unit,p)) ⟨rfl,a⟩).2))
  simpa only [sep_rows] using on_heaps ((lift_triple.mp t).independent hc.prog u R)

/-- Policy equality is needed only on actual local inputs. This is a
proof rule for the existing command model and permits arbitrary Q. -/
theorem independent_on (t : Triple P c Q) (hc : Program c)
    (same : ∀ ⦃s⦄, P s → ∀ ⦃h⦄, s.has h → ∀ a b, c h a = c h b)
    (R : HCtx Loc) : Triple (Sep P R) c (Sep Q R) := by
  have u : ∀ ⦃s⦄, CSL.Sep (UnitAtom emp) P s → ∀ ⦃x⦄, s.has x →
      ∀ a b, lift c x a = lift c x b := by
    intro s t x m a b
    obtain ⟨r,rfl,q⟩ := unroll t
    change (c x.2 a >>= fun h => pure (Value.unit,h)) =
      (c x.2 b >>= fun h => pure (Value.unit,h))
    rw [same q m.2 a b]
  simpa only [sep_rows] using on_heaps ((lift_triple.mp t).independent_on hc.prog u R)

theorem common (t : Triple P c Q) (hc : Program c)
    (shared : ∀ u, Q u → ∃ w, D w ∧ ∀ v, Q v → v ≤ u → w ≤ v) (R : HCtx Loc) :
    Triple (Sep P R) c (Lower (Sep D R)) := by
  have u : ∀ x, CSL.Sep (UnitAtom emp) Q x → ∃ y, CSL.Sep (UnitAtom emp) D y ∧
      ∀ z, CSL.Sep (UnitAtom emp) Q z → z ≤ x → y ≤ z := by
    intro x m
    obtain ⟨v,rfl,b⟩ := unroll m
    obtain ⟨w,h,i⟩ := shared v b
    refine ⟨rows w,(unit_rows _ _).mpr h,?_⟩
    intro z k d
    obtain ⟨a,rfl,q⟩ := unroll k
    have l := i a q (fun p t => (d (x := (.unit,p)) ⟨rfl,t⟩).2)
    exact fun _ t => ⟨t.1,l t.2⟩
  simpa only [lower_rows,sep_rows] using on_heaps ((lift_triple.mp t).common hc.prog u R)


theorem tight_atom (F : HProp Loc) : Tight (Atom F) :=
  fun _ _ m b _ => Group.ext fun h => (m h).trans (b h).symm

/-- Merging exact contributions requires a witness per index. The
single atom of the union alone does not enforce this. -/
theorem sumOf_atom {I : Type} [Nonempty I] (A : I → HProp Loc) (r : Group (Heap Loc)) :
    SumOf (fun i => Atom (A i)) r ↔
      (∀ i, ∃ h, A i h) ∧ Atom (fun h => ∃ i, A i h) r := by
  constructor
  · rintro ⟨u,rfl,m⟩
    refine ⟨fun i => ?_,fun h => ?_⟩
    · obtain ⟨x,t⟩ := (u i).live
      exact ⟨x,(m i x).mp t⟩
    · exact exists_congr fun i => m i h
  · rintro ⟨live,t⟩
    exact ⟨fun i => ⟨A i,live i⟩,Group.ext t,fun _ _ => Iff.rfl⟩

theorem tight_sumOf_atom {I : Type} [Nonempty I] (A : I → HProp Loc) :
    Tight (SumOf fun i => Atom (A i)) :=
  fun _ _ h k l => tight_atom _ ((sumOf_atom _ _).mp h).2 ((sumOf_atom _ _).mp k).2 l

/-- The tight evidence may be a separate functional contract. -/
theorem independent_of (t : Triple P c Q) (hc : Program c)
    (extra : Triple P c D) (tight : Tight D) (R : HCtx Loc) :
    Triple (Sep P R) c (Sep Q R) := by
  have a : Tight (Both Q D) := fun _ _ x y l => tight x.2 y.2 l
  apply (independent (t.both extra) hc a R).weaken
  rintro _ ⟨u,v,m,b,d,e⟩
  exact ⟨u,v,m.1,b,d,e⟩

theorem common_atom (t : Triple P c (Lower (Atom F))) (hc : Program c) (R : HCtx Loc) :
    Triple (Sep P R) c (Lower (Sep (Atom F) R)) := by
  apply common t hc
  rintro _ ⟨w,_,m⟩
  refine ⟨w,m,?_⟩
  rintro _ ⟨s,l,b⟩ _ h u
  exact l ((b h).mpr ((m h).mp u))

end
end CSL.Cmd
