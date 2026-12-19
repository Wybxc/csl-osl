import CSL.ReceiptCases
import CSL.Lifecycle

/-! A client keeps a former pointer as data. Equality with a fresh
pointer is legal both when the old cell exists and when it has been freed. -/
namespace CSL.Pointer
noncomputable section
open Classical HeapLang Receipt
variable {Loc : Type} [InfiniteLoc Loc]

def check (former : Value Loc) : Comp Loc :=
  withParam (fun p _ => [heap| let: q := ref #() in Free q ;; q = p]) former

theorem program (p : Value Loc) : Prog (check p) := withParam_prog _ _

theorem eval (p : Value Loc) (x : Row Loc) (a : Allocator Loc) (z) :
    check p x a z ↔ ∃ q, a.offers x.2 q ∧ z = some (.bool (decide (Value.loc q = p)),x.2) := by
  change (Raw.letIn (Raw.ref (Raw.val .unit)) fun q =>
    Raw.letIn (Raw.release (Raw.val q)) fun _ => Raw.equal (Raw.val q) (Raw.val p)).run x a z ↔ _
  simp only [Raw.equal,Raw.binary_val,Raw.let_run,Raw.ref_val,Raw.free_val]
  rw [seq,extend_apply,Outcome.bind_mem]
  have pop (q) (e : a.offers x.2 q) (y) :
      CSL.free (.loc q) (.loc q,x.2.put q (some .unit)) a y ↔ y = some (.unit,x.2) := by
    rw [CSL.free,access_hit (Heap.get_put ..)]
    simp [Heap.put_same (a.clear e)]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨q,u,e⟩,t⟩)
    · contradiction
    · cases Option.some.inj e
      exact ⟨q,u,(seq_single _ (pop q u) _).mp t⟩
  · rintro ⟨q,u,t⟩
    refine .inr ⟨_,⟨q,u,rfl⟩,?_⟩
    exact (seq_single _ (pop q u) _).mpr t

/-- Agreement with the earlier scratch-cell example, including all
nondeterministic outcomes. The extra write and read were redundant. -/
theorem scratch_eq (p : Value Loc) :
    check p = Scratch.run .unit .unit (fun q _ => if q = p then .bool true else .bool false) := by
  funext x a z; apply propext
  rw [eval,Scratch.eval]
  apply exists_congr; intro q
  by_cases e : Value.loc q = p <;> simp [e]

theorem owned (p old : Value Loc) (R : HCtx Loc) :
    Triple (Sep (UnitAtom (pt p old)) R) (check p)
      (Sep (Atom fun v h => v = .bool false ∧ pt p old h) R) := by
  rw [scratch_eq]
  exact Scratch.compare_owned _ _ _ _ _ _ _ _

theorem dangling (p : Loc) :
    Triple (UnitAtom emp) (check (.loc p))
      (Upper (Atom fun v h => (∃ b, v = .bool b) ∧ emp h)) := by
  rw [unit_emp,scratch_eq]
  apply Scratch.contract
  intro q; split <;> exact ⟨⟨_,rfl⟩,rfl⟩

def mixed (p : Loc) : Comp Loc := either (constVal .unit) (check (.loc p))

theorem mixed_code (p : Loc) :
    withParam (fun v _ => choose [heap| #()] [heap| let: q := ref #() in Free q ;; q = v])
      (.loc p) = mixed p := by
  funext x a z; apply propext; apply exists_congr; intro b; cases b <;> rfl

theorem mixed_common (p : Loc) (R : HCtx Loc) :
    Triple (Sep (UnitAtom emp) R) (mixed p) (Lower (Sep (UnitAtom emp) R)) := by
  have t : Triple (UnitAtom emp) (constVal .unit) (UnitAtom (Loc := Loc) emp) := by
    rw [unit_emp]; exact Triple.const _ _
  apply (t.either (dangling p)).common (.either (.constVal _) (program _))
  intro u _
  refine ⟨Group.one (.unit,Heap.emp),by rw [unit_emp]; exact fun _ => Iff.rfl,?_⟩
  intro v hv _
  obtain ⟨s,t,rfl,b,_⟩ := plus_iff.mp hv
  rw [unit_emp,atRow_iff] at b
  subst s
  exact fun _ h => .inl h

/-- One fixed policy consults the flag. Neither program can read it. -/
private def pick (flag p q : Loc) (h : Heap Loc) :=
  if h.get flag = some (.bool true) then p else q

private def inputs (flag : Loc) := tensor (Group.one (.unit,Heap.emp)) (flags flag)

private theorem starts (flag : Loc) :
    Sep (UnitAtom emp) (· = flags flag) (inputs flag) := by
  rw [unit_emp]
  exact ⟨_,_,by rintro _ _ rfl _; exact Heap.emp_disj _,rfl,fun _ => Iff.rfl,rfl⟩

private theorem exits_iff {k : Comp Loc} {r : Cap Loc} {flag : Loc} {a : Allocator Loc}
    (h : Sees (extend k (fixed a (inputs flag))) r) (y : Row Loc) :
    r.has y ↔ ∃ b, k (.unit,cache flag b) a (some y) := by
  rw [fixed_exit h]; constructor
  · rintro ⟨_,⟨_,_,rfl,⟨g,rfl⟩,rfl⟩,b⟩
    exact ⟨g,by simpa [attach] using b⟩
  · rintro ⟨g,b⟩
    exact ⟨_,⟨_,_,rfl,⟨g,rfl⟩,rfl⟩,by simpa [attach] using b⟩

/-- The obstruction holds for every possible decomposition. -/
private theorem no_rectangle {flag : Loc} {r : Cap Loc} (answer : Bool → Value Loc)
    (ne : answer false ≠ answer true)
    (tracks : ∀ y, r.has y → ∀ b, y.2.get flag = some (.bool b) → y.1 = answer b)
    (Q : Ctx Loc) : ¬ Lower (Sep Q (· = flags flag)) r := by
  rintro ⟨_,l,s,T,d,rfl,_,e⟩
  change T = flags flag at e; subst T
  obtain ⟨x,hx⟩ := s.live
  have z (b : Bool) : x.1 = answer b := by
    apply tracks (attach x (cache flag b)) (l ⟨x,_,hx,⟨b,rfl⟩,rfl⟩) b
    rw [attach,Heap.join_comm (d hx ⟨b,rfl⟩)]
    exact Heap.join_owned (Heap.get_cell ..)
  exact ne ((z false).symm.trans (z true))

variable {flag p q : Loc}

private theorem offers (a : p ≠ flag) (c : q ≠ flag) (b : Bool) (r : Loc) :
    (prefer (pick flag p q)).offers (cache flag b) r ↔ r = (if b then p else q) := by
  have e : pick flag p q (cache flag b) = (if b then p else q) := by
    cases b <;> simp [pick,cache]
  have clear : (cache flag b).get (pick flag p q (cache flag b)) = none := by
    rw [e]; split
    · exact Heap.get_other _ _ a
    · exact Heap.get_other _ _ c
  rw [prefer_free clear,e]

private theorem check_at (a : p ≠ flag) (c : q ≠ flag) (d : q ≠ p) (b : Bool) (z) :
    check (.loc p) (.unit,cache flag b) (prefer (pick flag p q)) z ↔
      z = some (.bool b,cache flag b) := by
  rw [eval]; simp only [offers a c,exists_eq_left]
  cases b <;> simp [d]

theorem dangling_no_common (a : p ≠ flag) (c : q ≠ flag) (d : q ≠ p) (Q : Ctx Loc) :
    ¬ Triple (Sep (UnitAtom emp) (· = flags flag)) (check (.loc p))
      (Lower (Sep Q (· = flags flag))) := by
  intro t
  obtain ⟨r,h,g⟩ := t.run (fixed_sees (prefer (pick flag p q)) _) (starts flag)
  refine no_rectangle Value.bool (by simp) ?_ Q g
  intro y hy b e
  obtain ⟨i,m⟩ := (exits_iff h _).mp hy
  cases Option.some.inj ((check_at a c d i _).mp m)
  simpa [cache] using e

theorem alloc_no_common (a : p ≠ flag) (c : q ≠ flag) (d : q ≠ p)
    (w : Value Loc) (Q : Ctx Loc) :
    ¬ Triple (Sep (UnitAtom emp) (· = flags flag)) (alloc w)
      (Lower (Sep Q (· = flags flag))) := by
  intro t
  obtain ⟨r,h,g⟩ := t.run (fixed_sees (prefer (pick flag p q)) _) (starts flag)
  refine no_rectangle (fun b => .loc (if b then p else q)) (by simp [d]) ?_ Q g
  intro y hy b e
  obtain ⟨i,u,m,s⟩ := (exits_iff h _).mp hy
  cases Option.some.inj s
  have ne : flag ≠ u := by
    intro ef; have clear := Allocator.clear _ m; rw [← ef] at clear
    simp [cache] at clear
  have eq : i = b := by simpa [Heap.get_other _ _ ne,cache] using e
  subst i; exact congrArg Value.loc ((offers a c _ _).mp m)

theorem mixed_not_independent (a : p ≠ flag) (c : q ≠ flag) (d : q ≠ p) (Q : Ctx Loc) :
    ¬ Triple (Sep (UnitAtom emp) (· = flags flag)) (mixed p)
      (Sep Q (· = flags flag)) := by
  intro t
  obtain ⟨r,h,s,T,legal,e,_,g⟩ := t.run (fixed_sees (prefer (pick flag p q)) _) (starts flag)
  change T = flags flag at g; subst T
  have hit : r.has (.bool true,cache flag true) :=
    (exits_iff h _).mpr ⟨true,(either_eval ..).mpr (.inr ((check_at a c d ..).mpr rfl))⟩
  rw [e] at hit
  obtain ⟨x,_,hx,_,eq⟩ := hit
  have vx : x.1 = .bool true := (congrArg Prod.fst eq).symm
  have other : r.has (attach x (cache flag false)) := by
    rw [e]; exact ⟨x,_,hx,⟨false,rfl⟩,rfl⟩
  have ev : (attach x (cache flag false)).2.get flag = some (.bool false) := by
    rw [attach,Heap.join_comm (legal hx ⟨false,rfl⟩)]
    exact Heap.join_owned (Heap.get_cell ..)
  obtain ⟨i,m⟩ := (exits_iff h _).mp other
  rcases (either_eval ..).mp m with u|u
  · have vu : x.1 = .unit := congrArg Prod.fst (Option.some.inj u)
    simp [vu] at vx
  · have val := Option.some.inj ((check_at a c d i _).mp u)
    rw [val] at ev
    have vi : x.1 = .bool i := congrArg Prod.fst val
    have et : i = true := Value.bool.inj (vi.symm.trans vx)
    simp [cache,et] at ev

end
end CSL.Pointer
