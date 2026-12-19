import CSL.Total
import CSL.Triple

/-! Passing the whole result of a nondeterministic expression.
Only direct images and inverse images of actual contributions are used.
No environments or variable-indexed quantifiers are added to CSL. -/
namespace CSL
noncomputable section
variable {A B I X : Type}

/-- Any cover of a projected group can be lifted to a cover of the
original group. Contributions may overlap. Surjectivity onto the entire
codomain is unnecessary. -/
theorem Group.image_merge_iff [Nonempty I] (r : Group A) (p : A → B) (s : I → Group B) :
    r.image p = Group.merge s ↔
    ∃ t : I → Group A, r = Group.merge t ∧ ∀ i, (t i).image p = s i := by
  constructor
  · intro e
    have onto (i : I) (y) (u : (s i).has y) : ∃ x, r.has x ∧ y = p x := by
      change (r.image p).has y
      rw [e]; exact ⟨i,u⟩
    let t (i : I) : Group A := ⟨fun x => r.has x ∧ (s i).has (p x),by
      obtain ⟨y,h⟩ := (s i).live
      obtain ⟨x,m,rfl⟩ := onto i y h
      exact ⟨x,m,h⟩⟩
    refine ⟨t,?_,?_⟩
    · ext x
      constructor
      · intro u
        have m : (r.image p).has (p x) := ⟨x,u,rfl⟩
        rw [e] at m
        obtain ⟨i,h⟩ := m
        exact ⟨i,u,h⟩
      · rintro ⟨_,h,_⟩; exact h
    · intro i
      ext y
      constructor
      · rintro ⟨_,⟨_,u⟩,rfl⟩; exact u
      · intro u
        obtain ⟨x,h,rfl⟩ := onto i y u
        exact ⟨x,⟨h,u⟩,rfl⟩
  · rintro ⟨t,rfl,h⟩
    ext y
    constructor
    · rintro ⟨x,⟨i,u⟩,rfl⟩
      exact ⟨i,by rw [← h i]; exact ⟨x,u,rfl⟩⟩
    · rintro ⟨i,u⟩
      rw [← h i] at u
      obtain ⟨x,m,rfl⟩ := u
      exact ⟨x,⟨i,m⟩,rfl⟩

namespace Total

/-- The complete evaluation relation, with the input kept temporarily. -/
theorem graph_mem (r : Group X) (k : X → Group B) (x : X) (y : B) :
    (run (fun u => (k u).image (Prod.mk u)) r).has (x,y) ↔ r.has x ∧ (k x).has y := by
  simp [run,Group.image]

theorem graph_result (r : Group X) (k : X → Group B) :
    (run (fun u => (k u).image (Prod.mk u)) r).image Prod.snd = run k r := by
  ext y
  constructor
  · rintro ⟨⟨x,b⟩,m,rfl⟩
    exact ⟨x,(graph_mem ..).mp m⟩
  · rintro ⟨x,u,t⟩
    exact ⟨(x,y),(graph_mem ..).mpr ⟨u,t⟩,rfl⟩

/-- Fresh-result elimination in the first-order total setting.
A represents full old rows, p selects the old coordinates relevant to
evaluation, and the post sees just these coordinates and the new result.
Allow arbitrary extra coordinates in the extension. The guard specifies
all results for each actual old key. Only that projection is unique. -/
theorem fresh_iff (r : Group A) (p : A → X) (k : X → Group B)
    (Q : Group (X × B) → Prop) :
    (∀ (Z : Type) (s : Group Z) (old : Z → A) (out : Z → B), s.image old = r →
      (∀ x, (r.image p).has x → ∀ y,
        (s.image fun z => (p (old z),out z)).has (x,y) ↔ (k x).has y) →
      Q (s.image fun z => (p (old z),out z))) ↔
    Q (run (fun x => (k x).image (Prod.mk x)) (r.image p)) := by
  let R (s : Group (X × B)) := ∀ x y, s.has (x,y) ↔ (r.image p).has x ∧ (k x).has y
  have eq (s) (e : R s) :
      s = run (fun x => (k x).image (Prod.mk x)) (r.image p) :=
    Group.ext fun ⟨x,y⟩ => (e x y).trans (graph_mem ..).symm
  constructor
  · intro all
    let s := run (fun a => (k (p a)).image (Prod.mk a)) r
    have keep : s.image Prod.fst = r := by
      ext a
      constructor
      · rintro ⟨⟨b,y⟩,m,rfl⟩
        exact ((graph_mem r (fun a => k (p a)) _ y).mp m).1
      · intro m
        obtain ⟨y,t⟩ := (k (p a)).live
        exact ⟨(a,y),(graph_mem r (fun a => k (p a)) a y).mpr ⟨m,t⟩,rfl⟩
    have full : R (s.image fun z => (p z.1,z.2)) := by
      intro x y
      constructor
      · rintro ⟨⟨a,b⟩,m,e⟩
        obtain ⟨u,v⟩ := (graph_mem r (fun a => k (p a)) a b).mp m
        cases e
        exact ⟨⟨a,u,rfl⟩,v⟩
      · rintro ⟨⟨a,m,rfl⟩,t⟩
        exact ⟨(a,y),(graph_mem r (fun a => k (p a)) a y).mpr ⟨m,t⟩,rfl⟩
    rw [← eq _ full]
    exact all _ s Prod.fst Prod.snd keep fun x m y =>
      (full x y).trans ⟨And.right,fun u => ⟨m,u⟩⟩
  · intro q Z s old out keep guard
    have full : R (s.image fun z => (p (old z),out z)) := by
      intro x y
      constructor
      · intro t
        have m : (r.image p).has x := by
          obtain ⟨z,u,e⟩ := t
          exact ⟨old z,by rw [← keep]; exact ⟨z,u,rfl⟩,congrArg Prod.fst e⟩
        exact ⟨m,(guard x m y).mp t⟩
      · exact fun h => (guard x h.1 y).mpr h.2
    rw [eq _ full]; exact q

/-- Moving every output cover to a cover of the original inputs would
eliminate exactly the genuinely multivalued maps. This concerns one
execution's contributions, not a separate logical rule about proofs. -/
theorem input_cover_iff (k : X → Group B) :
    (∀ (J : Type) [Nonempty J] (r : Group X) (s : J → Group B),
      run k r = Group.merge s →
      ∃ t : J → Group X, r = Group.merge t ∧ ∀ i, run k (t i) = s i) ↔
    ∀ x, ∃ y, k x = Group.one y := by
  constructor
  · intro lift x
    obtain ⟨y,h⟩ := (k x).live
    let s (i : Bool) := cond i (Group.one y) (k x)
    have e : run k (.one x) = Group.merge s := by
      rw [run_one]
      apply Group.eq_of_incl
      · exact fun _ m => ⟨false,m⟩
      · rintro b ⟨i,m⟩
        cases i
        · exact m
        · exact (show b = y from m).symm ▸ h
    obtain ⟨t,base,out⟩ := lift Bool _ s e
    have one : t true = Group.one x := by
      have only (u) (m : (t true).has u) : u = x := by
        change (Group.one x).has u
        rw [base]; exact ⟨true,m⟩
      obtain ⟨w,m⟩ := (t true).live
      cases only w m
      exact Group.ext fun b => ⟨only b,by rintro rfl; exact m⟩
    exact ⟨y,by simpa [s,one] using out true⟩
  · intro single J _ r s
    obtain ⟨p,h⟩ := Classical.axiomOfChoice single
    have e (u : Group X) : run k u = u.image p := by
      ext y
      simp [run,h,Group.one,Group.image]
    rw [e,Group.image_merge_iff]
    rintro ⟨t,b,d⟩
    exact ⟨t,b,fun i => (e _).trans (d i)⟩

end Total

variable {Loc : Type} [InfiniteLoc Loc]

/-- Hiding temporary data commutes with context sum for assertions on
the retained coordinates. The function can forget arbitrary information. -/
theorem sumOf_image [Nonempty I] (r : Cap Loc) (p : Row Loc → Row Loc)
    (Q : I → Ctx Loc) :
    SumOf Q (r.image p) ↔ SumOf (fun i s => Q i (s.image p)) r := by
  constructor
  · rintro ⟨s,e,h⟩
    obtain ⟨t,u,d⟩ := (Group.image_merge_iff r p s).mp e
    exact ⟨t,u,fun i => (show Q i ((t i).image p) by rw [d]; exact h i)⟩
  · rintro ⟨t,e,h⟩
    exact ⟨_,(Group.image_merge_iff ..).mpr ⟨t,e,fun _ => rfl⟩,h⟩

/-- The contributors can always be chosen inside the true indexed
output. No new assignment of policies is necessary. Conversely, an
indexed cover by legal contributors gives a legal visible sum. -/
theorem sat_sumOf_iff [Nonempty I] (X : Collect Loc) (Q : I → Ctx Loc) :
    Sat (observe X) (SumOf Q) ↔
      ∃ t : I → Collect Loc, X = (fun a z => ∃ i, t i a z) ∧
        ∀ i, Sat (observe (t i)) (Q i) := by
  constructor
  · rintro ⟨_,h,s,rfl,u⟩
    refine ⟨fun i => restrict X (s i),?_,fun i =>
      ⟨s i,restrict_sees h (by exact fun _ m => ⟨i,m⟩),u i⟩⟩
    funext a z; apply propext
    constructor
    · intro m
      cases z with
      | none => exact False.elim (h.safe ⟨a,m⟩)
      | some x =>
        obtain ⟨i,p⟩ := seen h m
        exact ⟨i,⟨x,m,p,rfl⟩⟩
    · rintro ⟨_,_,m,_,rfl⟩; exact m
  · rintro ⟨t,rfl,u⟩
    obtain ⟨s,e⟩ := Classical.axiomOfChoice u
    refine ⟨Group.merge s,⟨?_,?_⟩,s,rfl,fun i => (e i).2⟩
    · rintro ⟨a,i,m⟩
      exact (e i).1.safe ⟨a,m⟩
    · intro x; constructor
      · rintro ⟨a,i,m⟩
        exact ⟨i,((e i).1.mem x).mp ⟨a,m⟩⟩
      · rintro ⟨i,h⟩
        obtain ⟨a,m⟩ := ((e i).1.mem x).mpr h
        exact ⟨a,i,m⟩

/-- A partial, heap-changing computation has a graph of actual normal
exits. It may have lost some of its sources. Safety is checked on the
full outcome and nonemptiness is enforced by the graph witness. -/
theorem exit_graph_iff (c : Comp Loc) (X : Collect Loc) (Q : Ctx Loc) :
    Sat (observe (extend c X)) Q ↔
      ¬ observe (extend c X) none ∧
      ∃ t : Group (Row Loc × Row Loc),
        (∀ x y, t.has (x,y) ↔ ∃ a, X a (some x) ∧ c x a (some y)) ∧
        Q (t.image Prod.snd) := by
  have range (t : Group (Row Loc × Row Loc))
      (e : ∀ x y, t.has (x,y) ↔ ∃ a, X a (some x) ∧ c x a (some y)) (y) :
      observe (extend c X) (some y) ↔ (t.image Prod.snd).has y := by
    constructor
    · rintro ⟨a,m⟩
      obtain ⟨x,h,u⟩ := step.mp m
      exact ⟨(x,y),(e x y).mpr ⟨a,h,u⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,u,rfl⟩
      obtain ⟨a,h,v⟩ := (e x _).mp u
      exact ⟨a,step.mpr ⟨x,h,v⟩⟩
  constructor
  · rintro ⟨s,h,q⟩
    obtain ⟨y,m⟩ := s.live
    obtain ⟨a,x,u,v⟩ := (exit_iff h y).mp m
    let t : Group (Row Loc × Row Loc) :=
      ⟨fun z => ∃ b, X b (some z.1) ∧ c z.1 b (some z.2),(x,y),a,u,v⟩
    have e : t.image Prod.snd = s :=
      Group.ext fun z => (range t (fun _ _ => Iff.rfl) z).symm.trans (h.mem z)
    exact ⟨h.safe,t,fun _ _ => Iff.rfl,e.symm ▸ q⟩
  · rintro ⟨safe,t,e,q⟩
    exact ⟨_,⟨safe,range t e⟩,q⟩

/-- Precisely when can a chosen old coordinate be viewed as preserved?
A successful source is required per key, not necessarily per row.
The relation remembers old data temporarily, not as the new heap. -/
theorem source_projection_iff {c : Comp Loc} {X : Collect Loc} {r : Cap Loc}
    {t : Group (Row Loc × Row Loc)} (h : Sees X r)
    (e : ∀ x y, t.has (x,y) ↔ ∃ a, X a (some x) ∧ c x a (some y)) (p : Row Loc → B) :
    (t.image fun z => p z.1) = r.image p ↔
    ∀ x, r.has x → ∃ a u y, p u = p x ∧ X a (some u) ∧ c u a (some y) := by
  constructor
  · intro eq x m
    have z : (t.image fun z => p z.1).has (p x) := by rw [eq]; exact ⟨x,m,rfl⟩
    obtain ⟨⟨u,y⟩,w,d⟩ := z
    obtain ⟨a,b,g⟩ := (e u y).mp w
    exact ⟨a,u,y,d.symm,b,g⟩
  · intro all
    ext b
    constructor
    · rintro ⟨⟨x,y⟩,u,rfl⟩
      obtain ⟨_,m,_⟩ := (e _ _).mp u
      exact ⟨x,seen h m,rfl⟩
    · rintro ⟨x,m,rfl⟩
      obtain ⟨a,u,y,d,g,v⟩ := all _ m
      exact ⟨(u,y),(e _ _).mpr ⟨a,g,v⟩,d.symm⟩

end
end CSL
