import CSL.Uniform
import CSL.Steps

/-! One counter and two guards separate uniform progress on a fixed
group from uniformity over all inputs or over an infinite output set. -/
namespace CSL.Counter
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

def positive (p : Var) : Expr Loc := [heap| #0 < !p]
def spend (p : Var) : Expr Loc := [heap| p <- (!p - #1)]
def coin (_ : Var) : Expr Loc := choose [heap| #true] [heap| #false]

theorem positive_eval {p : Loc} {h : Heap Loc} {i : Int}
    (e : h.get p = some (.int i)) (a : Allocator Loc) (z) :
    fromInput positive (.loc p,h) a z ↔ z = some (.bool (decide (0 < i)),h) := by
  change (Raw.intOp (fun u v => .bool (decide (u < v))) (Raw.val (.int 0))
    (Raw.load (Raw.val (.loc p)))).run (.loc p,h) a z ↔ _
  unfold Raw.intOp
  rw [Raw.let_run,Raw.load_val,seq_single _ (read_hit e _ a)]
  simp only [input,Raw.let_val]
  rfl

theorem spend_eval {p : Loc} {h : Heap Loc} {i : Int}
    (e : h.get p = some (.int i)) (a : Allocator Loc) (z) :
    fromInput spend (.loc p,h) a z ↔ z = some (.unit,h.put p (some (.int (i-1)))) := by
  change (Raw.store (Raw.val (.loc p)) (Raw.intOp (fun u v => .int (u-v))
    (Raw.load (Raw.val (.loc p))) (Raw.val (.int 1)))).run (.loc p,h) a z ↔ _
  unfold Raw.store Raw.intOp
  rw [Raw.let_val,Raw.let_assoc,Raw.let_run,Raw.load_val,seq_single _ (read_hit e _ a)]
  simp only [input,Raw.let_val,Raw.call_val]
  exact access_hit e _ _ _ _

/-- Both guards restore the input heap. A continuing step then writes
the predecessor and the next test uses the original lexical pointer. -/
private theorem advance (t : Var → Expr Loc) {p : Loc} {h : Heap Loc} {i : Int}
    (e : h.get p = some (.int i)) (n : Nat) (a : Allocator Loc)
    (safe : ∀ z, fromInput t (.loc p,h) a z → ∃ b, z = some (.bool b,h)) (z) :
    fromInput (fun x => unroll (t x) (spend x) (n+1)) (.loc p,h) a z ↔
      (fromInput t (.loc p,h) a (some (.bool true,h)) ∧
        fromInput (fun x => unroll (t x) (spend x) n) (.loc p,h.put p (some (.int (i-1)))) a z) ∨
      (fromInput t (.loc p,h) a (some (.bool false,h)) ∧ z = some (.unit,h)) := by
  let ρ := fun _ : Nat => Value.loc p
  have atVar (q : Var)
      (u : ∀ w, ((t q).eval 1 ρ).run (.loc p,h) a w → ∃ b, w = some (.bool b,h))
      (g : ∀ w, ((spend q).eval 1 ρ).run (.loc p,h) a w ↔
        w = some (.unit,h.put p (some (.int (i-1))))) :
      ((unroll (t q) (spend q) (n+1)).eval 1 ρ).run (.loc p,h) a z ↔
        (((t q).eval 1 ρ).run (.loc p,h) a (some (.bool true,h)) ∧
          ((unroll (t q) (spend q) n).eval 1 ρ).run (.loc p,h.put p (some (.int (i-1)))) a z) ∨
        (((t q).eval 1 ρ).run (.loc p,h) a (some (.bool false,h)) ∧ z = some (.unit,h)) := by
    let tail := (unroll (t q) (spend q) n).eval 1 ρ
    change (Raw.ifThenElse ((t q).eval 1 ρ)
      (Raw.letIn ((spend q).eval 1 ρ) fun _ => tail) (Raw.val .unit)).run _ _ _ ↔ _
    rw [Raw.if_cases _ _ u,Raw.seq_run,seq_single _ g]
    rw [tail.closed .unit (.loc p) _]
    rfl
  exact atVar _ safe (spend_eval e a)


/-- Fuel includes the final, false test. This equation also holds with
any additional cells in the heap. -/
theorem countdown {p : Loc} {h : Heap Loc} (n m : Nat)
    (e : h.get p = some (.int n)) (a : Allocator Loc) (z) :
    fromInput (fun x => unroll (positive x) (spend x) m) (.loc p,h) a z ↔
      n+1 ≤ m ∧ z = some (.unit,h.put p (some (.int 0))) := by
  induction n generalizing h m with
  | zero =>
    cases m with
    | zero => exact ⟨fun u => False.elim u,fun t => False.elim (Nat.not_succ_le_zero _ t.1)⟩
    | succ m =>
      rw [advance positive e m a (fun w u => ⟨_,(positive_eval e a w).mp u⟩)]
      have d : h.get p = some (.int 0) := e
      simp [positive_eval e,Heap.put_same d]
  | succ n ih =>
    cases m with
    | zero => exact ⟨fun u => False.elim u,fun t => False.elim (Nat.not_succ_le_zero _ t.1)⟩
    | succ m =>
      rw [advance positive e m a (fun w u => ⟨_,(positive_eval e a w).mp u⟩)]
      have d : ((n+1 : Nat) : Int) - 1 = n := by omega
      have pos : (0 : Int) < (n+1 : Nat) := by omega
      rw [d,ih m (Heap.get_put ..),Heap.put_put]
      simp only [positive_eval e,decide_eq_true pos,Option.some.injEq,Prod.mk.injEq,
        Value.bool.injEq,reduceCtorEq,and_true,true_and,false_and,or_false,Nat.succ_le_succ_iff]

theorem countdown_full {p : Loc} {h : Heap Loc} (n : Nat)
    (e : h.get p = some (.int n)) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| while: #0 < !x do x <- (!x - #1)]) (.loc p,h) a z ↔
      z = some (.unit,h.put p (some (.int 0))) := by
  change fromInput (fun x => whileDo (positive x) (spend x)) (.loc p,h) a z ↔ _
  rw [unroll_union positive spend]
  constructor
  · rintro ⟨m,u⟩; exact ((countdown n m e a z).mp u).2
  · exact fun u => ⟨n+1,(countdown n _ e a z).mpr ⟨Nat.le_refl _,u⟩⟩

private theorem coin_eval (x : Row Loc) (a : Allocator Loc) (z) :
    fromInput coin x a z ↔ z = some (.bool true,x.2) ∨ z = some (.bool false,x.2) := by
  constructor
  · rintro ⟨b,u⟩; cases b
    · exact .inr u
    · exact .inl u
  · rintro (u|u)
    · exact ⟨true,u⟩
    · exact ⟨false,u⟩

/-- A coin instead of the counter test allows exactly m distinct
final heaps at depth m, starting from any integer. -/
theorem choice_count {p : Loc} {h : Heap Loc} {i : Int}
    (e : h.get p = some (.int i)) (m : Nat) (a : Allocator Loc) (z) :
    fromInput (fun x => unroll (coin x) (spend x) m) (.loc p,h) a z ↔
      ∃ n : Nat, n < m ∧ z = some (.unit,h.put p (some (.int (i-n)))) := by
  induction m generalizing h i with
  | zero =>
    constructor
    · exact fun u => False.elim u
    · rintro ⟨n,t,_⟩; omega
  | succ m ih =>
    have safe (w) (u : fromInput coin (.loc p,h) a w) : ∃ b, w = some (.bool b,h) := by
      rcases (coin_eval ..).mp u with g|g
      · exact ⟨true,g⟩
      · exact ⟨false,g⟩
    rw [advance coin e m a safe,ih (Heap.get_put ..)]
    simp only [coin_eval,Option.some.injEq,Prod.mk.injEq,Value.bool.injEq,
      reduceCtorEq,and_true,true_or,or_true,true_and,Heap.put_put]
    constructor
    · rintro (⟨n,u,g⟩|g)
      · exact ⟨n+1,by omega,by rw [show i - ((n+1 : Nat) : Int) = i-1-n by omega]; exact g⟩
      · exact ⟨0,by omega,by simpa [Heap.put_same e] using g⟩
    · rintro ⟨n,u,g⟩
      cases n with
      | zero => exact .inr (by simpa [Heap.put_same e] using g)
      | succ n =>
        left
        exact ⟨n,by omega,by rw [show i-1-n = i - ((n+1 : Nat) : Int) by omega]; exact g⟩


def timers (p : Loc) : Value Loc → HProp Loc :=
  fun v h => ∃ n : Nat, (v,h) = (.loc p,Heap.cell p (.int n))

/-- One contract accepts every nonempty set of external timers. -/
theorem all_timers (p : Loc) :
    Triple (Upper (Atom (timers p)))
      (fromInput (fun x => whileDo (positive x) (spend x)))
      (AtRow (.unit,Heap.cell p (.int 0))) := by
  rw [← upper_atRow]
  apply Triple.rows
  rintro x ⟨n,e⟩
  change x = (.loc p,Heap.cell p (.int n)) at e
  subst x
  change Triple _ _ (Upper (AtRow _))
  rw [upper_atRow]
  apply Triple.point
  intro a z
  have q := countdown_full n (Heap.get_cell p (.int n)) a z
  simpa only [Heap.cell,Heap.put_put,positive,spend] using q

theorem no_depth_for_all (p : Loc) (n : Nat) (Q : Ctx Loc) :
    ¬ Triple (Upper (Atom (timers p)))
      (fromInput (fun x => unroll (positive x) (spend x) n)) Q := by
  intro spec
  let x : Row Loc := (.loc p,Heap.cell p (.int n))
  have m : Upper (Atom (timers p)) (Group.one x) :=
    upper_atom.mpr (by rintro _ rfl; exact ⟨n,rfl⟩)
  obtain ⟨_,u⟩ := spec.progress .allFree m
  have g := ((countdown n n (Heap.get_cell p (.int n)) _ _).mp u).1
  omega

/-- A fixed exact group containing all timers has a one-test witness
despite having no largest input. -/
theorem one_test (p : Loc) :
    Triple (Atom (timers p)) (fromInput (fun x => unroll (positive x) (spend x) 1))
      (AtRow (.unit,Heap.cell p (.int 0))) := by
  rw [← upper_atRow]
  apply upper_of_below ((all_timers p).strengthen (fun r m => ⟨r,Group.incl_refl _,m⟩))
  · rw [unroll_union]
    exact fun _ _ _ u => ⟨1,u⟩
  · intro r m
    refine ⟨(.loc p,Heap.cell p (.int 0)),(m _).mpr ⟨0,rfl⟩,fun a => ?_⟩
    exact ⟨_,(countdown 0 1 (Heap.get_cell p (.int 0)) a _).mpr ⟨Nat.le_refl _,rfl⟩⟩


def balances (p : Loc) : Value Loc → HProp Loc :=
  fun v h => ∃ n : Nat, (v,h) = (.unit,Heap.cell p (.int (0-n)))

theorem all_balances (p : Loc) :
    Triple (AtRow (.loc p,Heap.cell p (.int 0)))
      (fromInput (fun x => whileDo (coin x) (spend x))) (Atom (balances p)) := by
  let start : Row Loc := (.loc p,Heap.cell p (.int 0))
  let out : Cap Loc := ⟨row (balances p),(.unit,Heap.cell p (.int 0)),0,by simp⟩
  rw [unroll_union]
  apply (triple_atom_iff out).mpr
  constructor
  · intro r g x hx a z u
    have eq : x = start := (g x).mp hx
    subst x
    obtain ⟨m,t⟩ := u
    obtain ⟨n,_,d⟩ := (choice_count (Heap.get_cell p (.int 0)) m a z).mp t
    rw [Heap.cell,Heap.put_put] at d
    exact ⟨_,d,n,rfl⟩
  · rintro y ⟨n,e⟩ r u
    change y = (.unit,Heap.cell p (.int (0-n))) at e
    subst y
    refine ⟨start,(u _).mpr rfl,fun a =>
      ⟨(.unit,Heap.cell p (.int (0-n))),⟨n+1,?_⟩,rfl⟩⟩
    apply (choice_count (Heap.get_cell p (.int 0)) (n+1) a _).mpr
    exact ⟨n,Nat.lt_succ_self n,by simp only [Heap.cell,Heap.put_put]⟩

theorem no_depth_for_balances (p : Loc) (m : Nat) :
    ¬ Triple (AtRow (.loc p,Heap.cell p (.int 0)))
      (fromInput (fun x => unroll (coin x) (spend x) m)) (Atom (balances p)) := by
  intro spec
  obtain ⟨s,f,q⟩ := spec.test .allFree (.loc p,Heap.cell p (.int 0)) (fun _ => Iff.rfl)
  let y : Row Loc := (.unit,Heap.cell p (.int (0-m)))
  have u := (f.mem y).mpr ((q y).mpr ⟨m,rfl⟩)
  obtain ⟨n,k,e⟩ := (choice_count (Heap.get_cell p (.int 0)) m .allFree _).mp u
  have eq := congrArg (fun w : Row Loc => w.2.get p) (Option.some.inj e)
  simp [y] at eq
  omega


/-- In the finite-answer theorem, one fixed address per question is
not a shared finite set of addresses for the entire family. -/
theorem each_address (p : Loc) :
    Renaming.Supported (fun s => ∀ y : Row Loc, (s.onRow y).1 = .loc p → y.1 = .loc p) := by
  refine ⟨[p],fun s f y u => ?_⟩
  change s.act y.1 = .loc p at u
  apply (s.act_eq _ _).mp
  rw [u,Renaming.act,f p (by simp)]

theorem some_address (a : Allocator Loc) :
    ∃ p : Loc, ∃ y, fromInput (fun _ => [heap| ref #()]) (.unit,Heap.emp) a (some y) ∧
      y.1 = .loc p := by
  obtain ⟨p,u⟩ := a.ready Heap.emp
  refine ⟨p,(.loc p,Heap.cell p .unit),?_,rfl⟩
  change (Raw.ref (Raw.val .unit)).run (.unit,Heap.emp) a _
  rw [Raw.ref_val]
  exact ⟨p,u,rfl⟩

theorem no_finite_addresses (xs : List Loc) :
    ∃ a : Allocator Loc, ∀ p ∈ xs, ∀ y,
      fromInput (fun _ => [heap| ref #()]) (.unit,Heap.emp) a (some y) → y.1 ≠ .loc p := by
  obtain ⟨q,m⟩ := InfiniteLoc.fresh xs
  let pick := fun _ : Heap Loc => q
  refine ⟨prefer pick,?_⟩
  intro p u y t eq
  change (Raw.ref (Raw.val .unit)).run (.unit,Heap.emp) (prefer pick) (some y) at t
  rw [Raw.ref_val] at t
  obtain ⟨r,g,h⟩ := t
  have e : r = q := (prefer_free (h := Heap.emp) (pick := pick) rfl _).mp g
  cases Option.some.inj h
  exact m ((Value.loc.inj eq).symm.trans e ▸ u)

theorem no_common_support :
    ¬ Renaming.Supported (fun s => ∀ p : Loc, ∀ y : Row Loc,
      (s.onRow y).1 = .loc p → y.1 = .loc p) := by
  intro sup
  obtain ⟨xs,k⟩ := finite_answers (.unit,Heap.emp) (fun _ : Loc => fun _ => [heap| ref #()])
    (fun p v _ => v = .loc p) sup some_address
  obtain ⟨a,u⟩ := no_finite_addresses xs
  obtain ⟨p,m,y,t,g⟩ := k a
  exact u p m y t g

end
end CSL.Counter
