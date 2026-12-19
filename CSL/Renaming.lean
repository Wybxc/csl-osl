import CSL.HeapLang

/-! Addresses carry only identity. This is a theorem about the generated
interface, never a test for deciding whether a denotation is an expression.
An involution suffices for every transposition of two addresses. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type}

structure Renaming (Loc : Type) where
  loc : Loc → Loc
  loc_loc : ∀ p, loc (loc p) = p

namespace Renaming
variable (s : Renaming Loc)
attribute [simp] loc_loc

@[simp] def act : Value Loc → Value Loc
  | .unit => .unit
  | .int i => .int i
  | .bool b => .bool b
  | .loc p => .loc (s.loc p)
  | .pair u v => .pair (act u) (act v)

@[simp] theorem twice (u : Value Loc) : s.act (s.act u) = u := by
  induction u <;> simp_all

@[simp] theorem act_eq (u v : Value Loc) : s.act u = s.act v ↔ u = v :=
  ⟨fun e => by simpa using congrArg s.act e,congrArg _⟩

variable [InfiniteLoc Loc]

def heap (h : Heap Loc) : Heap Loc where
  get p := (h.get (s.loc p)).map s.act
  finite := by
    obtain ⟨xs,hx⟩ := h.finite
    refine ⟨xs.map s.loc,fun p hp => ?_⟩
    have n : s.loc p ∉ xs := fun e => hp (List.mem_map.mpr ⟨_,e,s.loc_loc p⟩)
    rw [hx _ n]; rfl

@[simp] theorem get (h : Heap Loc) (p : Loc) :
    (s.heap h).get (s.loc p) = (h.get p).map s.act := by
  simp [heap]

@[simp] theorem heap_heap (h : Heap Loc) : s.heap (s.heap h) = h := by
  apply Heap.ext; intro p
  change ((s.heap h).get (s.loc p)).map s.act = _
  rw [get]; cases h.get p <;> simp

@[simp] theorem emp : s.heap Heap.emp = Heap.emp := by ext; rfl

theorem put (h : Heap Loc) (p : Loc) (v : Option (Value Loc)) :
    s.heap (h.put p v) = (s.heap h).put (s.loc p) (v.map s.act) := by
  apply Heap.ext; intro q
  by_cases e : q = s.loc p
  · subst q; simp
  have ne : s.loc q ≠ p := fun d => e ((s.loc_loc q).symm.trans (congrArg s.loc d))
  rw [Heap.get_other _ _ e]
  change ((h.put p v).get (s.loc q)).map s.act = _
  rw [Heap.get_other _ _ ne]; rfl

/-- Rename the input of a policy back, then rename the offered locations.
The same transformed policy is used in the entire execution. -/
def policy (a : Allocator Loc) : Allocator Loc where
  offers h p := a.offers (s.heap h) (s.loc p)
  ready h := by
    obtain ⟨p,hp⟩ := a.ready (s.heap h)
    exact ⟨s.loc p,by rw [loc_loc]; exact hp⟩
  clear := by
    intro h p hp
    have e := a.clear hp
    rw [get] at e
    cases u : h.get p <;> simp_all

@[simp] theorem offers (a : Allocator Loc) (h : Heap Loc) (p : Loc) :
    (s.policy a).offers (s.heap h) (s.loc p) ↔ a.offers h p := by
  simp [policy]

def onRow (x : Row Loc) : Row Loc := (s.act x.1,s.heap x.2)

@[simp] theorem row_row (x : Row Loc) : s.onRow (s.onRow x) = x := by
  simp [onRow]

@[simp] theorem map_none (z : Option (Row Loc)) : z.map s.onRow = none ↔ z = none := by
  cases z <;> simp

@[simp] theorem map_some (z : Option (Row Loc)) (x : Row Loc) :
    z.map s.onRow = some (s.onRow x) ↔ z = some x := by
  cases z with
  | none => simp
  | some y =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun e => by simpa using congrArg s.onRow e,congrArg _⟩

def Related (f g : Comp Loc) := ∀ x a z, f x a z ↔ g (s.onRow x) (s.policy a) (z.map s.onRow)

variable {s} {f g k l : Comp Loc}

theorem Related.seq (u : s.Related f g) (v : s.Related k l) :
    s.Related (f ;; k) (g ;; l) := by
  intro x a z
  simp only [CSL.seq,extend_apply,Outcome.bind_mem,map_none]
  apply or_congr (and_congr Iff.rfl (u x a none))
  constructor
  · rintro ⟨y,h,t⟩
    exact ⟨s.onRow y,(u x a _).mp h,(v y a z).mp t⟩
  · rintro ⟨y,h,t⟩
    refine ⟨s.onRow y,(u x a _).mpr ?_,(v _ a _).mpr ?_⟩
    · simpa using h
    · simpa using t

theorem Related.input {f g : Value Loc → Comp Loc} (h : ∀ v, s.Related (f v) (g (s.act v))) :
    s.Related (input f) (input g) := fun x => h x.1 x

theorem Related.const (s : Renaming Loc) (v : Value Loc) :
    s.Related (constVal v) (constVal (s.act v)) :=
  fun x _ z => (s.map_some z (v,x.2)).symm

theorem Related.alloc (s : Renaming Loc) (v : Value Loc) :
    s.Related (CSL.alloc v) (CSL.alloc (s.act v)) := by
  intro x a z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨s.loc p,(s.offers _ _ _).mpr hp,by simp [onRow,put,act]⟩
  · rintro ⟨q,hq,e⟩
    have eq := s.loc_loc q
    generalize hp : s.loc q = p at eq
    subst q
    refine ⟨p,(s.offers _ _ _).mp hq,(s.map_some ..).mp ?_⟩
    simpa [onRow,put,act] using e

theorem Related.access (s : Renaming Loc) (p : Value Loc) {f g : Value Loc → Value Loc × Option (Value Loc)}
    (h : ∀ v, g (s.act v) = (s.act (f v).1,(f v).2.map s.act)) :
    s.Related (access p f) (access (s.act p) g) := by
  rintro ⟨v,u⟩ a z
  cases p with
  | loc q =>
    change _ ↔ CSL.access (.loc (s.loc q)) g (s.act v,s.heap u) (s.policy a) (z.map s.onRow)
    rw [access_loc,access_loc,get]
    cases e : u.get q with
    | none => exact (s.map_none z).symm
    | some w =>
      simp only [Option.map_some,h]
      have t := (s.map_some z ((f w).1,u.put q (f w).2)).symm
      simpa only [onRow,put] using t
  | _ => exact (s.map_none z).symm

theorem Related.fault (s : Renaming Loc) :
    s.Related Raw.fault.run Raw.fault.run := fun _ _ z => (s.map_none z).symm

theorem Related.branch (u : s.Related f g) (v : s.Related k l) :
    s.Related (CSL.branch Raw.isTrue f k) (CSL.branch Raw.isTrue g l) := by
  apply Related.input
  intro w
  have e : Raw.isTrue (s.act w) = Raw.isTrue w := by cases w <;> rfl
  rw [e]; split
  · exact u
  · exact v

theorem Related.loop (u : s.Related f g) :
    s.Related (CSL.loop Raw.isTrue f) (CSL.loop Raw.isTrue g) := by
  have step (n) : s.Related (approx Raw.isTrue f n) (approx Raw.isTrue g n) := by
    induction n with
    | zero => exact fun _ _ _ => Iff.rfl
    | succ n ih =>
      simp only [approx,turn]
      exact (u.seq ih).branch (fun x _ z => (s.map_some z x).symm)
  exact fun x a z => exists_congr fun i => step i x a z

theorem Related.onFalse (u : s.Related f g) :
    s.Related (Raw.onFalse f) (Raw.onFalse g) := by
  apply Related.input
  intro v; cases v with
  | bool b => cases b; exact u; exact Related.fault s
  | _ => exact Related.fault s

theorem Related.letIn {e e' : Raw.Expr Loc} {b b' : Value Loc → Raw.Expr Loc}
    (u : s.Related e.run e'.run) (v : ∀ w, s.Related (b w).run (b' (s.act w)).run) :
    s.Related (Raw.letIn e b).run (Raw.letIn e' b').run :=
  u.seq (.input v)

theorem Related.intOp {e e' f f' : Raw.Expr Loc} (op : Int → Int → Value Loc)
    (h : ∀ i j, s.act (op i j) = op i j)
    (u : s.Related e.run e'.run) (v : s.Related f.run f'.run) :
    s.Related (Raw.intOp op e f).run (Raw.intOp op e' f').run := by
  unfold Raw.intOp
  apply Related.letIn v; intro y
  apply Related.letIn u; intro x
  cases x <;> cases y <;> first | exact Related.fault s | skip
  rename_i i j
  have a := Related.const s (op i j)
  rw [h] at a
  exact a

end Renaming

open Renaming
variable [InfiniteLoc Loc]

/-- Construction preserves renaming, even with open lexical variables.
No premise restricts the policy or the input heap. -/
theorem Generated.rename {e : (Nat → Value Loc) → Raw.Expr Loc} (h : Generated e)
    (s : Renaming Loc) (ρ : Nat → Value Loc) :
    s.Related (e ρ).run (e (s.act ∘ ρ)).run := by
  induction h generalizing ρ with
  | var i => exact Related.const s (ρ i)
  | unit => exact Related.const s .unit
  | int i => exact Related.const s (.int i)
  | bool b => exact Related.const s (.bool b)
  | diverge => exact fun _ _ _ => Iff.rfl
  | fault => exact Related.fault s
  | letIn i _ _ ie ik =>
    unfold bindAt
    apply Related.letIn (ie ρ)
    intro w
    have eq : s.act ∘ (fun j => if j = i then w else ρ j) =
        (fun j => if j = i then s.act w else (s.act ∘ ρ) j) := by
      funext j; by_cases a : j = i <;> simp [a]
    have u := ik (fun j => if j = i then w else ρ j)
    rw [eq] at u
    exact u
  | invoke _ _ ie ib =>
    apply Related.letIn (ie ρ)
    intro w; exact ib (fun _ => w)
  | thenDo _ _ ie ik => exact (ie ρ).seq (ik ρ)
  | choices _ ih => exact fun x a z => exists_congr fun i => ih i ρ x a z
  | pair _ _ il ir =>
    unfold Raw.binary
    apply Related.letIn (ir ρ); intro v
    apply Related.letIn (il ρ); intro u
    exact Related.const s (.pair u v)
  | project b _ ih =>
    unfold Raw.project
    apply Related.letIn (ih ρ)
    intro w; cases w with
    | pair u v => cases b; exact Related.const s v; exact Related.const s u
    | _ => exact Related.fault s
  | ref _ ih => exact (ih ρ).seq (.input (Related.alloc s))
  | load _ ih =>
    apply Related.seq (ih ρ); apply Related.input; intro v
    exact Related.access s v (fun _ => rfl)
  | release _ ih =>
    apply Related.seq (ih ρ); apply Related.input; intro v
    exact Related.access s v (fun _ => rfl)
  | store _ _ ip ie =>
    unfold Raw.store
    apply Related.letIn (ie ρ); intro w
    apply Related.seq (ip ρ); apply Related.input; intro v
    exact Related.access s v (fun _ => rfl)
  | equal _ _ il ir =>
    unfold Raw.equal Raw.binary
    apply Related.letIn (ir ρ); intro v
    apply Related.letIn (il ρ); intro u
    classical
    have eq : decide (s.act u = s.act v) = decide (u = v) := by
      apply Bool.eq_iff_iff.mpr
      simp
    dsimp only
    rw [eq]
    exact Related.const s (.bool (decide (u = v)))
  | arith op _ _ il ir =>
    exact Related.intOp _ (fun _ _ => rfl) (il ρ) (ir ρ)
  | cmp op _ _ il ir =>
    exact Related.intOp _ (fun _ _ => rfl) (il ρ) (ir ρ)
  | ite _ _ _ it ie ik => exact (it ρ).seq ((ie ρ).branch (ik ρ).onFalse)
  | loop _ _ it ie =>
    exact (it ρ).seq (((ie ρ).seq (it ρ)).loop.seq (Related.const s .unit).onFalse)

theorem Expr.rename (e : Expr Loc) (s : Renaming Loc) : s.Related e.run e.run :=
  (e.generated 0).rename s (fun _ => .unit)

theorem fromInput_rename (k : Var → Expr Loc) (s : Renaming Loc) :
    s.Related (fromInput k) (fromInput k) := by
  unfold fromInput
  apply Related.input
  intro w
  apply Generated.rename
  exact Expr.generated _ _

/-- Parameterized code renames the caller's extra argument as well. -/
theorem withParam_rename (k : Var → Var → Expr Loc) (p : Value Loc) (s : Renaming Loc) :
    s.Related (withParam k p) (withParam k (s.act p)) := by
  unfold withParam
  apply Related.input
  intro w
  have eq : s.act ∘ (fun i : Nat => if i = 0 then p else w) =
      (fun i => if i = 0 then s.act p else s.act w) := by
    funext i; cases i <;> rfl
  rw [← eq]
  apply Generated.rename
  exact Expr.generated _ _

end
end CSL.HeapLang
