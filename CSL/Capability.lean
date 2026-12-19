import CSL.Simulation

/-! Visible assertions range over nonempty groups. Only the outer satisfaction
judgement can see an invalid Outcome. A heap group carries no row coordinate. -/
namespace CSL
noncomputable section

structure Group (A : Type) where
  has : SetOf A
  live : ∃ x, has x

namespace Group
variable {A B I : Type}

@[ext] theorem ext {r s : Group A} (h : ∀ x, r.has x ↔ s.has x) : r = s := by
  cases r; cases s; cases funext (fun x => propext (h x)); rfl

instance : LE (Group A) := ⟨fun r s => ∀ ⦃x⦄, r.has x → s.has x⟩

theorem incl_refl (r : Group A) : r ≤ r := fun _ h => h
theorem incl_trans {r s t : Group A} (h : r ≤ s) (k : s ≤ t) : r ≤ t :=
  fun _ x => k (h x)
theorem eq_of_incl {r s : Group A} (h : r ≤ s) (k : s ≤ r) : r = s :=
  ext fun _ => ⟨fun e => h e, fun e => k e⟩

def one (x : A) : Group A := ⟨fun y => y = x, x, rfl⟩
def image (r : Group A) (f : A → B) : Group B :=
  ⟨fun y => ∃ x, r.has x ∧ y = f x, by
    obtain ⟨x,h⟩ := r.live
    exact ⟨_,x,h,rfl⟩⟩
def union (r s : Group A) : Group A :=
  ⟨fun x => r.has x ∨ s.has x, by
    obtain ⟨x,h⟩ := r.live
    exact ⟨x,.inl h⟩⟩
def merge [Nonempty I] (r : I → Group A) : Group A :=
  ⟨fun x => ∃ i, (r i).has x, by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨x,h⟩ := (r i).live
    exact ⟨x,i,h⟩⟩

end Group

abbrev Cap (Loc : Type) [InfiniteLoc Loc] := Group (Row Loc)
abbrev Ctx (Loc : Type) [InfiniteLoc Loc] := Cap Loc → Prop
abbrev HProp (Loc : Type) [InfiniteLoc Loc] := Heap Loc → Prop
abbrev HCtx (Loc : Type) [InfiniteLoc Loc] := Group (Heap Loc) → Prop

variable {Loc : Type} [InfiniteLoc Loc] {I S : Type}

/-- `m` is precisely the embedding of a nonempty group, with no fault. -/
structure Represents {A : Type} (m : Outcome A) (r : Group A) : Prop where
  safe : ¬ m none
  mem : ∀ x, m (some x) ↔ r.has x

theorem Represents.unique {A : Type} {m : Outcome A} {r s : Group A}
    (hr : Represents m r) (hs : Represents m s) : r = s :=
  Group.ext fun x => (hr.mem x).symm.trans (hs.mem x)

def Sat (m : Outcome S) (P : Group S → Prop) := ∃ r, Represents m r ∧ P r

theorem sat_iff {m : Outcome S} {r : Group S} (hm : Represents m r) (P : Group S → Prop) :
    Sat m P ↔ P r := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact (hs.unique hm) ▸ h
  · exact fun h => ⟨r,hm,h⟩

theorem invalid_sat {m : Outcome S}
    (bad : m none ∨ ¬ ∃ x, m (some x)) (P : Group S → Prop) : ¬ Sat m P := by
  rintro ⟨r,h,_⟩
  obtain ⟨x,hx⟩ := r.live
  exact bad.elim h.safe (fun e => e ⟨x,(h.mem x).mpr hx⟩)

def Entails (P Q : Group S → Prop) := ∀ ⦃r⦄, P r → Q r
infix:45 " ⊢ᶜ " => Entails

def Both (P Q : Group S → Prop) : Group S → Prop := fun r => P r ∧ Q r
def Neg (P : Group S → Prop) : Group S → Prop := fun r => ¬ P r
def AllOf (P : I → Group S → Prop) : Group S → Prop := fun r => ∀ i, P i r
def Alt (P : I → Group S → Prop) : Group S → Prop := fun r => ∃ i, P i r

def emp : HProp Loc := fun h => h = Heap.emp
def pt (p w : Value Loc) : HProp Loc := fun h =>
  ∃ q : Loc, p = Value.loc q ∧ h = Heap.cell q w

theorem pt_address {p w : Value Loc} {h : Heap Loc} (e : pt p w h) : ∃ q, p = .loc q := by
  obtain ⟨q,rfl,_⟩ := e
  exact ⟨q,rfl⟩

@[simp] theorem pt_loc (p : Loc) (w : Value Loc) :
    pt (.loc p) w = fun h => h = Heap.cell p w := by
  funext h; simp [pt]

def hsep (F G : HProp Loc) : HProp Loc := fun h =>
  ∃ f g, f.disj g ∧ h = f.join g ∧ F f ∧ G g
def wand (F G : HProp Loc) : HProp Loc := fun h =>
  ∀ f, h.disj f → F f → G (h.join f)

/-- In the public interface a value selects a heap assertion. This is the
only conversion needed when interpreting it on a semantic row. -/
def row (φ : Value Loc → HProp Loc) : Row Loc → Prop := fun x => φ x.1 x.2
def Atom (φ : Value Loc → HProp Loc) : Ctx Loc := fun r => ∀ x, r.has x ↔ row φ x

/-- Every semantic row predicate is admitted, without a second lifting. -/
theorem atom_curry (p : Row Loc → Prop) (r : Cap Loc) :
    Atom (Function.curry p) r ↔ ∀ x, r.has x ↔ p x := Iff.rfl

theorem atom_has {s r : Cap Loc} : Atom (Function.curry s.has) r ↔ r = s :=
  ⟨fun e => Group.ext e, by rintro rfl; exact fun _ => Iff.rfl⟩

/-- Unit convention and singleton case of Atom. Neither changes its binding. -/
def UnitAtom (F : HProp Loc) : Ctx Loc := Atom (fun v h => v = Value.unit ∧ F h)
def AtRow (x : Row Loc) : Ctx Loc := Atom (fun v h => (v,h) = x)

theorem atRow_iff (r : Cap Loc) (x : Row Loc) : AtRow x r ↔ r = Group.one x :=
  atom_has (s := Group.one x)

def Upper (P : Group S → Prop) : Group S → Prop := fun r => ∃ s, r ≤ s ∧ P s
def Lower (P : Group S → Prop) : Group S → Prop := fun r => ∃ s, s ≤ r ∧ P s

/-- A nonempty sum. Binary sums and fusion reuse the same witnesses. -/
def SumOf [Nonempty I] (P : I → Group S → Prop) : Group S → Prop :=
  fun r => ∃ s : I → Group S, r = Group.merge s ∧ ∀ i, P i (s i)
def Plus (P Q : Group S → Prop) : Group S → Prop := SumOf (fun b : Bool => cond b P Q)
def Fusion (P : Group S → Prop) : Group S → Prop :=
  fun r => ∃ (J : Type) (_ : Nonempty J), SumOf (fun _ : J => P) r

theorem plus_iff {P Q : Group S → Prop} {r : Group S} :
    Plus P Q r ↔ ∃ s t, r = s.union t ∧ P s ∧ Q t := by
  constructor
  · rintro ⟨s,rfl,p⟩
    refine ⟨s true,s false,?_,p true,p false⟩
    apply Group.ext; intro x
    constructor
    · rintro ⟨b,h⟩; cases b
      · exact .inr h
      · exact .inl h
    · rintro (h|h)
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
  · rintro ⟨s,t,rfl,p,q⟩
    refine ⟨(fun b => cond b s t),?_,?_⟩
    · apply Group.ext; intro x
      constructor
      · rintro (h|h)
        · exact ⟨true,h⟩
        · exact ⟨false,h⟩
      · rintro ⟨b,h⟩; cases b
        · exact .inr h
        · exact .inl h
    · intro b; cases b
      · exact q
      · exact p

theorem upper_atom {φ : Value Loc → HProp Loc} {r : Cap Loc} :
    Upper (Atom φ) r ↔ ∀ ⦃x⦄, r.has x → row φ x := by
  constructor
  · rintro ⟨s,h,e⟩ x hx
    exact (e x).mp (h hx)
  · intro h
    obtain ⟨x,hx⟩ := r.live
    exact ⟨⟨row φ,x,h hx⟩,fun _ e => h e,fun _ => Iff.rfl⟩

theorem lower_upper_atom {φ : Value Loc → HProp Loc} {r : Cap Loc} :
    Lower (Upper (Atom φ)) r ↔ ∃ x, r.has x ∧ row φ x := by
  constructor
  · rintro ⟨s,h,e⟩
    obtain ⟨x,hx⟩ := s.live
    exact ⟨x,h hx,upper_atom.mp e hx⟩
  · rintro ⟨x,hx,hp⟩
    refine ⟨Group.one x,by rintro _ rfl; exact hx,upper_atom.mpr ?_⟩
    rintro _ rfl; exact hp

theorem lower_atom {φ : Value Loc → HProp Loc} {r : Cap Loc} :
    Lower (Atom φ) r ↔ (∃ x, row φ x) ∧ ∀ x, row φ x → r.has x := by
  constructor
  · rintro ⟨s,h,e⟩
    obtain ⟨x,hx⟩ := s.live
    exact ⟨⟨x,(e x).mp hx⟩,fun y hy => h ((e y).mpr hy)⟩
  · rintro ⟨l,h⟩
    exact ⟨⟨row φ,l⟩,h,fun _ => Iff.rfl⟩

/-- Fusion can be checked by testing coverage. The reverse direction uses
singleton tests, available at the level of all semantic heap assertions. -/
theorem fusion_iff_tests {P : Ctx Loc} {r : Cap Loc} :
    Fusion P r ↔ ∀ φ : Value Loc → HProp Loc, Lower (Upper (Atom φ)) r →
      Lower (Both P (Lower (Upper (Atom φ)))) r := by
  constructor
  · rintro ⟨J,inst,s,rfl,h⟩ φ k
    obtain ⟨x,⟨i,hx⟩,u⟩ := lower_upper_atom.mp k
    exact ⟨s i,fun _ a => ⟨i,a⟩,h i,lower_upper_atom.mpr ⟨x,hx,u⟩⟩
  · intro h
    let J := {s : Cap Loc // s ≤ r ∧ P s}
    have cover (x) (hx : r.has x) : ∃ j : J, j.val.has x := by
      obtain ⟨s,l,p,k⟩ := h (fun v f => (v,f) = x) (lower_upper_atom.mpr ⟨x,hx,rfl⟩)
      obtain ⟨y,hy,e⟩ := lower_upper_atom.mp k
      change y = x at e
      exact ⟨⟨s,l,p⟩,e ▸ hy⟩
    obtain ⟨x,hx⟩ := r.live
    obtain ⟨i,_⟩ := cover x hx
    letI : Nonempty J := ⟨i⟩
    refine ⟨J,inferInstance,Subtype.val,?_,fun j => j.property.2⟩
    apply Group.ext; intro y
    exact ⟨cover y,by rintro ⟨j,hy⟩; exact j.property.1 hy⟩

/-- Evaluate P on the entire nonempty slice. Only the test binds a value. -/
def Cond (φ : Value Loc → HProp Loc) (P : Ctx Loc) : Ctx Loc := fun r =>
  ∀ s : Cap Loc, (∀ x, s.has x ↔ r.has x ∧ row φ x) → P s

def Cross (s : Cap Loc) (t : Group (Heap Loc)) :=
  ∀ ⦃x f⦄, s.has x → t.has f → x.2.disj f

def tensor (s : Cap Loc) (t : Group (Heap Loc)) : Cap Loc :=
  ⟨fun z => ∃ x f, s.has x ∧ t.has f ∧ z = attach x f, by
    obtain ⟨x,hx⟩ := s.live
    obtain ⟨f,hf⟩ := t.live
    exact ⟨_,x,f,hx,hf,rfl⟩⟩

def Sep (P : Ctx Loc) (R : HCtx Loc) : Ctx Loc := fun r =>
  ∃ s t, Cross s t ∧ r = tensor s t ∧ P s ∧ R t

abbrev Table (Loc : Type) [InfiniteLoc Loc] := Row Loc → Heap Loc → Prop

/-- A witness need not be functional and different splits may produce one visible row. -/
structure Splits (F : HProp Loc) (Z : Table Loc) (r s : Cap Loc) : Prop where
  legal : ∀ ⦃x f⦄, Z x f → x.2.disj f ∧ F f
  whole : ∀ z, r.has z ↔ ∃ x f, Z x f ∧ z = attach x f
  part : ∀ x, s.has x ↔ ∃ f, Z x f

def Resource (F : HProp Loc) (P : Ctx Loc) : Ctx Loc :=
  fun r => ∃ s Z, Splits F Z r s ∧ P s

end
end CSL
