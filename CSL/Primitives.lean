import CSL.Rules
import CSL.Frame

/-! The public cell contracts accept ordinary values. A points-to assertion
already supplies a valid location. A false precondition for an invalid value
does not describe its execution, which is the singleton fault outcome. -/
namespace CSL
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {P Q : Ctx Loc} {x y : Row Loc}

theorem cell_disjoint {p q : Loc} (ne : p ≠ q) (w u : Value Loc) :
    (Heap.cell p w).disj (Heap.cell q u) := by
  intro z
  by_cases e : z = p
  · subst z; exact .inr (Heap.get_other Heap.emp _ ne)
  · exact .inl (Heap.get_other Heap.emp _ e)

/-- A singleton has just one nonempty subgroup. -/
theorem upper_atRow (x : Row Loc) : Upper (AtRow x) = AtRow x := by
  funext r; apply propext
  constructor
  · intro e
    obtain ⟨u,hu⟩ := r.live
    have h (y) (hy : r.has y) : y = x := upper_atom.mp e hy
    apply (atRow_iff ..).mpr
    apply Group.ext; intro y
    change r.has y ↔ y = x
    exact ⟨h y,by rintro rfl; exact h u hu ▸ hu⟩
  · exact fun a => ⟨r,Group.incl_refl _,a⟩

theorem lower_atRow {x : Row Loc} {r : Cap Loc} : Lower (AtRow x) r ↔ r.has x := by
  constructor
  · rintro ⟨_,d,h⟩; exact d ((h x).mpr rfl)
  · exact fun h => ⟨Group.one x,by rintro _ rfl; exact h,fun _ => Iff.rfl⟩

/-- A convenient instance of ordinary frame. Only the input disjointness
is an obligation for the caller. -/
theorem Triple.frame_row {f : Heap Loc} (t : Triple (AtRow x) c (AtRow y)) (hc : Prog c)
    (d : x.2.disj f) : Triple (AtRow (attach x f)) c (AtRow (attach y f)) := by
  have image (z : Row Loc) : (Group.one z).image (fun w => attach w f) =
      Group.one (attach z f) := by
    apply Group.ext; intro w; simp [Group.image,Group.one]
  refine (t.frame hc (· = f)).consequence ?_ ?_
  · intro r a
    apply resource_fixed.mpr
    exact ⟨Group.one x,fun _ => Iff.rfl,by rintro _ rfl; exact d,
      ((atRow_iff ..).mp a).trans (image x).symm⟩
  · intro r a
    obtain ⟨s,b,_,e⟩ := resource_fixed.mp a
    apply (atRow_iff ..).mpr
    rw [e,(atRow_iff ..).mp b,image]

theorem unit_emp : UnitAtom (Loc := Loc) emp = AtRow (Value.unit,Heap.emp) := by
  funext r; simp [UnitAtom,Atom,row,emp,AtRow,Prod.ext_iff]

theorem atom_cell (p : Loc) (w v : Value Loc) :
    Atom (fun u h => u = v ∧ pt (Value.loc p) w h) = AtRow (v,Heap.cell p w) := by
  funext r; simp [Atom,row,AtRow,Prod.ext_iff]

theorem unit_cell (p : Loc) (w : Value Loc) :
    UnitAtom (pt (Value.loc p) w) = AtRow (Value.unit,Heap.cell p w) := atom_cell p w _

theorem plus_rows (x y : Row Loc) :
    Plus (AtRow x) (AtRow y) = Atom (fun v h => (v,h) = x ∨ (v,h) = y) := by
  funext r; apply propext; rw [plus_iff]
  constructor
  · rintro ⟨s,t,rfl,h,g⟩ z
    exact or_congr (h z) (g z)
  · intro h
    exact ⟨Group.one x,Group.one y,Group.ext h,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem Triple.dispatch {b : Value Loc → Comp Loc} {v : Value Loc} {h : Heap Loc}
    (t : Triple (AtRow (v,h)) (b v) Q) : Triple (AtRow (v,h)) (input b) Q := by
  apply t.inputAt (v := v)
  intro _ p; apply upper_atom.mpr; intro z hz
  exact congrArg Prod.fst (show z = (v,h) from (p z).mp hz)

theorem Triple.point (e : ∀ a z, c x a z ↔ z = some y) :
    Triple (AtRow x) c (AtRow y) := by
  apply Triple.image (fun _ => y)
  · intro r h u hu
    have eq : u = x := (h u).mp hu
    subst u; exact e
  · intro r _
    obtain ⟨u,h⟩ := r.live
    intro z
    constructor
    · rintro ⟨_,_,eq⟩; exact eq
    · exact fun eq => ⟨u,h,eq⟩

theorem Triple.const (x : Row Loc) (w : Value Loc) :
    Triple (AtRow x) (constVal w) (AtRow (w,x.2)) := Triple.point fun _ _ => Iff.rfl

/-- Open a points-to assertion once, at the boundary with semantic cells. -/
theorem Triple.of_pt {p w v : Value Loc} (t : ∀ q : Loc, p = Value.loc q →
    Triple (AtRow (v,Heap.cell q w)) c Q) :
    Triple (Atom (fun u h => u = v ∧ pt p w h)) c Q := by
  rintro X ⟨r,h,m⟩
  obtain ⟨x,hx⟩ := r.live
  obtain ⟨_,q,rfl,_⟩ := (m x).mp hx
  rw [atom_cell] at m
  exact (t q rfl).run h m

theorem Triple.read (p w v : Value Loc) :
    Triple (Atom (fun u h => u = v ∧ pt p w h)) (CSL.read p)
      (Atom (fun u h => u = w ∧ pt p w h)) := by
  apply Triple.of_pt; rintro q rfl
  rw [atom_cell]
  exact Triple.point fun a z => read_hit (Heap.get_cell q w) v a z

theorem Triple.write (p old w v : Value Loc) :
    Triple (Atom (fun u h => u = v ∧ pt p old h)) (CSL.write p w)
      (UnitAtom (pt p w)) := by
  apply Triple.of_pt; rintro q rfl
  rw [unit_cell]
  apply Triple.point
  intro a z
  rw [CSL.write,access_hit (Heap.get_cell q old)]
  simp [Heap.cell]

theorem Triple.free (p w v : Value Loc) :
    Triple (Atom (fun u h => u = v ∧ pt p w h)) (CSL.free p) (UnitAtom emp) := by
  apply Triple.of_pt; rintro q rfl
  rw [unit_emp]
  apply Triple.point
  intro a z
  rw [CSL.free,access_hit (Heap.get_cell q w)]
  simp [Heap.cell,Heap.put_same (Heap.get_emp q)]

theorem Triple.alloc (w v : Value Loc) :
    Triple (AtRow (v,Heap.emp)) (CSL.alloc w) (Upper (Atom fun p => pt p w)) := by
  refine (Triple.each (p := fun a h => (a,h) = (v,Heap.emp)) ?_).strengthen ?_
  · intro x e a
    change x = (v,Heap.emp) at e
    subst x
    obtain ⟨p,h⟩ := a.ready Heap.emp
    refine ⟨?_,⟨_,p,h,rfl⟩,?_⟩
    · rintro ⟨_,_,e⟩; contradiction
    · rintro y ⟨q,_,e⟩
      cases Option.some.inj e
      exact ⟨q,rfl,rfl⟩
  · exact fun r h => ⟨r,Group.incl_refl r,h⟩

/-- Use Input Sum over the actual rows. The original indexing of
each singleton is dealt with by the general rule. -/
theorem Triple.rows {p q : Value Loc → HProp Loc}
    (t : ∀ x, row p x → Triple (AtRow x) c (Upper (Atom q))) :
    Triple (Upper (Atom p)) c (Upper (Atom q)) := by
  rintro X ⟨r,h,hp⟩
  let I := {x // r.has x}
  obtain ⟨x,hx⟩ := r.live
  letI : Nonempty I := ⟨⟨x,hx⟩⟩
  have e : SumOf (fun i : I => AtRow i.val) r := by
    refine ⟨fun i => Group.one i.val,?_,fun _ _ => Iff.rfl⟩
    apply Group.ext; intro y
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩
  obtain ⟨s,u,g,eq,b⟩ := (Triple.sumOf (A := fun i : I => AtRow i.val)
    (B := fun _ => Upper (Atom q))
    (fun i => t i.val (upper_atom.mp hp i.property))).run h e
  subst s
  refine ⟨_,u,upper_atom.mpr ?_⟩
  rintro _ ⟨i,hy⟩; exact upper_atom.mp (b i) hy

theorem Triple.eachOut {q : Value Loc → HProp Loc} (t : Triple P c (AtRow y)) (e : row q y) :
    Triple P c (Upper (Atom q)) := by
  apply t.weaken
  intro r hr
  apply upper_atom.mpr
  intro z hz
  have h : z = y := (hr z).mp hz
  exact h.symm ▸ e

theorem Triple.only {q : Value Loc → HProp Loc} (t : Triple P c (Upper (Atom q)))
    (e : ∀ z, row q z → z = y) : Triple P c (AtRow y) := by
  apply t.weaken
  intro r hr z
  have g := upper_atom.mp hr
  obtain ⟨u,hu⟩ := r.live
  refine ⟨fun h => e z (g h),?_⟩
  intro h
  change z = y at h
  rw [h,← e u (g hu)]
  exact hu

theorem Triple.withCell {k : Value Loc → Comp Loc} {v w : Value Loc} {q : Value Loc → HProp Loc}
    (t : ∀ p : Value Loc, Triple (Atom (fun u h => u = p ∧ pt p w h)) (k p) (Upper (Atom q))) :
    Triple (AtRow (v,Heap.emp)) (CSL.alloc w ;; input k) (Upper (Atom q)) := by
  apply (Triple.alloc w v).bind
  apply Triple.rows
  rintro ⟨u,h⟩ ⟨p,e,b⟩
  change u = Value.loc p at e
  change h = Heap.cell p w at b
  subst u; subst h
  have a := t (Value.loc p)
  rw [atom_cell] at a
  exact a.dispatch

theorem Triple.readInput (w : Value Loc) :
    Triple (Upper (Atom fun p => pt p w)) (input CSL.read)
      (Upper (Atom fun v h => v = w ∧ ∃ p : Value Loc, pt p w h)) := by
  apply Triple.rows
  rintro ⟨u,h⟩ ⟨p,e,b⟩
  change u = Value.loc p at e
  change h = Heap.cell p w at b
  subst u; subst h
  have a := Triple.read (Value.loc p) w (Value.loc p)
  rw [atom_cell,atom_cell] at a
  exact a.dispatch.eachOut ⟨rfl,(Value.loc p),p,rfl,rfl⟩

theorem Triple.coin (u w : Value Loc) :
    Triple (UnitAtom emp) (CSL.either (constVal u) (constVal w))
      (Plus (Atom fun v h => v = u ∧ emp h) (Atom fun v h => v = w ∧ emp h)) := by
  rw [unit_emp]
  have one (a : Value Loc) : Atom (fun v h => v = a ∧ emp h) = AtRow (a,Heap.emp) := by
    funext r; simp [Atom,AtRow,row,emp,Prod.ext_iff]
  rw [one,one]
  exact (Triple.const _ _).either (Triple.const _ _)

end
end CSL
