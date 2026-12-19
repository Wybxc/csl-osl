import CSL.AccessClients
import CSL.Admission

/-! The old address and the notification cell are explicit parameters.
Two incomparable local domains suffice. Keeping a private allocation
live through the write repairs the dangling alias case. -/
namespace CSL.Notification
open HeapLang Classical
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- If a newly allocated address matches a saved identity, flag the
event. Compare releasing the temporary cell before and after the test. -/
def notify (early : Bool) (old flag : Var) : Expr Loc :=
  letIn [heap| ref #()] fun a =>
    let update := [heap| if: a = old then (flag <- #true) else #()]
    if early then [heap| Free a ;; {update}] else [heap| {update} ;; Free a]

private theorem code (early : Bool) (p : Loc) (q : Value Loc) (h : Heap Loc) :
    withParam (notify early) (.loc p) (q,h) =
      (alloc .unit ;; input fun a =>
        let update := if a = .loc p then CSL.write q (.bool true) else constVal .unit
        if early then CSL.free a ;; update else update ;; CSL.free a) (q,h) := by
  simp only [withParam,input,notify,letIn,bindAt,HeapLang.ref,unit,Raw.let_run,Raw.ref_val]
  apply congrFun _ (q,h)
  apply congrArg (seq (alloc .unit))
  funext x
  cases early <;>
    simp only [input,thenDo,ifThenElse,equal,var,HeapLang.bool,release,
      HeapLang.store,Raw.equal,Raw.binary_val,Raw.if_bool,Raw.seq_run,Raw.free_val,
      Bool.false_eq_true,ite_true,ite_false,Nat.one_ne_zero,decide_eq_true_eq]
  all_goals
    by_cases m : x.1 = .loc p <;> simp [m] <;> rfl

private theorem freed (h : Heap Loc) (a : Allocator Loc) {r : Loc}
    (m : a.offers h r) (v : Value Loc) (z) :
    CSL.free (.loc r) (v,h.put r (some .unit)) a z ↔ z = some (.unit,h) := by
  rw [CSL.free,access_hit (Heap.get_put ..)]
  simp [Heap.put_same (a.clear m)]

private theorem evaluation (early : Bool) (p : Loc) (q : Value Loc)
    (h : Heap Loc) (a : Allocator Loc) (z) :
    withParam (notify early) (.loc p) (q,h) a z ↔
      ∃ r, a.offers h r ∧
        if r = p then
          if early then CSL.write q (.bool true) (.unit,h) a z
          else (CSL.write q (.bool true) ;; CSL.free (.loc r)) (.loc r,h.put r (some .unit)) a z
        else z = some (.unit,h) := by
  rw [code,seq,extend_apply,Outcome.bind_mem]
  simp only [alloc,reduceCtorEq,and_false,exists_false,false_or,Option.some.injEq]
  have move (R : Row Loc → Prop) :
      (∃ y, (∃ r, a.offers h r ∧ y = (.loc r,h.put r (some .unit))) ∧ R y) ↔
      ∃ r, a.offers h r ∧ R (.loc r,h.put r (some .unit)) :=
    ⟨by rintro ⟨_,⟨r,m,rfl⟩,u⟩; exact ⟨r,m,u⟩,by rintro ⟨r,m,u⟩; exact ⟨_,⟨r,m,rfl⟩,u⟩⟩
  rw [move]
  apply exists_congr; intro r
  apply and_congr_right; intro m
  simp only [input,Value.loc.injEq]
  by_cases e : r = p <;> cases early <;>
    simp only [e,ite_true,ite_false,Bool.false_eq_true]
  · subst r; exact seq_single _ (freed h a m (.loc p)) _
  · rw [seq,extend]
    change (pure _ >>= CSL.free (.loc r)) a z ↔ _
    rw [pure_bind]; exact freed _ _ m _ _
  · rw [seq_single _ (freed h a m (.loc r))]
    rfl

/-- Owning the old address rules out a match, even with an invalid flag. -/
theorem retained {p : Loc} {h : Heap Loc} (taken : h.get p ≠ none)
    (early : Bool) (q : Value Loc) (a : Allocator Loc) (z) :
    withParam (notify early) (.loc p) (q,h) a z ↔ z = some (.unit,h) := by
  rw [evaluation]
  have miss {r} (m : a.offers h r) : r ≠ p := by
    rintro rfl; exact taken (a.clear m)
  constructor
  · rintro ⟨r,m,t⟩
    rw [ite_eq_right (miss m)] at t
    exact t
  · intro e
    obtain ⟨r,m⟩ := a.ready h
    exact ⟨r,m,by rw [ite_eq_right (miss m)]; exact e⟩

private theorem write_free {h : Heap Loc} {p q : Loc} {w : Value Loc}
    (m : h.get q = some w) (room : h.get p = none) (a : Allocator Loc) (z) :
    (CSL.write (.loc q) (.bool true) ;; CSL.free (.loc p))
        (.loc p,h.put p (some .unit)) a z ↔
      z = some (.unit,h.put q (some (.bool true))) := by
  have ne : q ≠ p := by rintro rfl; rw [room] at m; cases m
  have flag : (h.put p (some .unit)).get q = some w := by rw [Heap.get_other _ _ ne,m]
  have update : (h.put p (some .unit)).put q (some (.bool true)) =
      (h.put q (some (.bool true))).put p (some .unit) := by
    apply Heap.ext; intro v
    by_cases e : v = p
    · subst v; rw [Heap.get_other _ _ ne.symm,Heap.get_put,Heap.get_put]
    by_cases d : v = q
    · subst v; rw [Heap.get_other _ _ ne,Heap.get_put,Heap.get_put]
    rw [Heap.get_other _ _ d,Heap.get_other _ _ e,Heap.get_other _ _ e,Heap.get_other _ _ d]
  have write (y) :
      CSL.write (.loc q) (.bool true) (.loc p,h.put p (some .unit)) a y ↔
        y = some (.unit,(h.put q (some (.bool true))).put p (some .unit)) := by
    rw [CSL.write,access_hit flag,update]
  have empty : (h.put q (some (.bool true))).get p = none :=
    (Heap.get_other _ _ ne.symm).trans room
  rw [seq_single _ write,CSL.free,access_hit (Heap.get_put ..)]
  simp [Heap.put_same empty]

/-- Owning the notification cell permits both outcomes. Keep the
choice of fresh address in the equation until after the update. -/
theorem armed {h : Heap Loc} {q : Loc} {w : Value Loc} (owned : h.get q = some w)
    (early : Bool) (p : Loc) (a : Allocator Loc) (z) :
    withParam (notify early) (.loc p) (.loc q,h) a z ↔
      ∃ r, a.offers h r ∧ z = some (.unit,if r = p then h.put q (some (.bool true)) else h) := by
  rw [evaluation]
  apply exists_congr; intro r
  apply and_congr_right; intro m
  by_cases e : r = p
  · rw [ite_eq_left e,ite_eq_left e]
    cases early
    · exact write_free owned (a.clear m) _ _
    · exact access_hit owned (fun _ => (.unit,some (.bool true))) .unit a z
  · rw [ite_eq_right e,ite_eq_right e]

/-- The original code may release an alias of the flag. Safety
requires that either the old address or the flag is already owned. -/
theorem domain (p : Loc) (v : Value Loc) (h : Heap Loc) :
    (∀ a, ¬ withParam (notify true) (.loc p) (v,h) a none) ↔
      h.get p ≠ none ∨ ∃ q w, v = .loc q ∧ h.get q = some w := by
  constructor
  · intro safe
    by_cases free : h.get p = none
    · right
      apply (access_domain (fun _ => (.unit,some (.bool true))) v h).mp
      intro a bad
      apply safe (prefer (fun _ => p))
      rw [evaluation]
      refine ⟨p,(prefer_free free _).mpr rfl,?_⟩
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact bad
    · exact .inl free
  · rintro (present|⟨q,w,rfl,m⟩) a bad
    · cases (retained present true _ a _).mp bad
    · obtain ⟨_,_,e⟩ := (armed m true _ a _).mp bad
      cases e


/-- Exact local assertions. The old cell and the notification cell
need not be distinct, and the flag may even be a non-location. -/
theorem minimal_iff (p : Loc) (v : Value Loc) (h : Heap Loc) :
    minimal (fun l => ∀ a, ¬ withParam (notify true) (.loc p) (v,l) a none) h ↔
      ∃ w, pt (.loc p) w h ∨ pt v w h := by
  have cases' (l : Heap Loc) : (∀ a, ¬ withParam (notify true) (.loc p) (v,l) a none) ↔
      ∃ q w, (q = p ∨ v = .loc q) ∧ l.get q = some w := by
    rw [domain]
    constructor
    · rintro (here|⟨q,w,e,m⟩)
      · cases e : l.get p with
        | none => exact False.elim (here e)
        | some w => exact ⟨p,w,.inl rfl,e⟩
      · exact ⟨q,w,.inr e,m⟩
    · rintro ⟨q,w,(rfl|e),m⟩
      · left; rw [m]; simp
      · exact .inr ⟨q,w,e,m⟩
  rw [minimal_one_cell (fun q => q = p ∨ v = .loc q) cases']
  constructor
  · rintro ⟨q,w,(rfl|e),m⟩
    · exact ⟨w,.inl ⟨_,rfl,m⟩⟩
    · exact ⟨w,.inr ⟨q,e,m⟩⟩
  · rintro ⟨w,(m|⟨q,e,m⟩)⟩
    · rw [pt_loc] at m; exact ⟨p,w,.inl rfl,m⟩
    · exact ⟨q,w,.inr e,m⟩

/-- Agreement on those single cells suffices for arbitrary ordinary
postconditions and for clients consisting of several calls. -/
theorem defer_release (p : Loc) :
    Refines (withParam (notify false) (.loc p)) (withParam (notify true) (.loc p)) := by
  apply (refines_on_footprints (withParam_prog _ _) (withParam_prog _ _)).mpr
  intro v h small
  obtain ⟨w,m|⟨q,rfl,rfl⟩⟩ := (minimal_iff ..).mp small
  · rw [pt_loc] at m
    change h = Heap.cell p w at m
    subst h
    have owned : (Heap.cell p w).get p ≠ none := by simp
    funext a z; apply propext
    rw [retained owned,retained owned]
  · funext a z; apply propext
    rw [armed (Heap.get_cell q w),armed (Heap.get_cell q w)]

/-- Before the first release the flag can alias the new allocation.
With a delayed release this update is legitimate, and then erased. -/
theorem alias_safe (p : Loc) (a : Allocator Loc) (z) :
    withParam (notify false) (.loc p) (.loc p,.emp) a z ↔ z = some (.unit,Heap.emp) := by
  have update (y) :
      CSL.write (.loc p) (.bool true) (.loc p,Heap.emp.put p (some .unit)) a y ↔
        y = some (.unit,Heap.emp.put p (some (.bool true))) := by
    rw [CSL.write,access_hit (Heap.get_put ..)]; simp
  have hit : (CSL.write (.loc p) (.bool true) ;; CSL.free (.loc p))
      (.loc p,Heap.emp.put p (some .unit)) a z ↔ z = some (.unit,Heap.emp) := by
    rw [seq_single _ update,CSL.free,access_hit (Heap.get_put ..)]
    simp [Heap.put_same (Heap.get_emp p)]
  rw [evaluation]
  simp only [Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨r,_,t⟩
    by_cases e : r = p
    · subst r; rw [ite_eq_left rfl] at t; exact hit.mp t
    · rw [ite_eq_right e] at t; exact t
  · intro e
    obtain ⟨r,m⟩ := a.ready .emp
    refine ⟨r,m,?_⟩
    by_cases same : r = p
    · subst r; rw [ite_eq_left rfl]; exact hit.mpr e
    · rw [ite_eq_right same]; exact e

theorem not_reverse (p : Loc) :
    ¬ Refines (withParam (notify true) (.loc p)) (withParam (notify false) (.loc p)) := by
  intro sub
  have safe : ∀ a, ¬ withParam (notify false) (.loc p) (.loc p,.emp) a none :=
    fun a bad => by cases (alias_safe _ a _).mp bad
  have eq := sub _ safe
  have wrong : ∀ a, ¬ withParam (notify true) (.loc p) (.loc p,.emp) a none := by
    rw [eq]; exact safe
  simp [domain] at wrong


/-- The replacement preserves every public specification of the old
call. This one describes a flag initially set to false. -/
theorem flag_spec (p q : Loc) (early : Bool) :
    Triple (AtRow (.loc q,Heap.cell q (.bool false))) (withParam (notify early) (.loc p))
      (Upper (UnitAtom fun h => ∃ b, pt (.loc q) (.bool b) h)) := by
  rw [← upper_atRow]
  apply Triple.each
  intro x hx a
  have e : x = (.loc q,Heap.cell q (.bool false)) := hx
  subst x
  have step := armed (Heap.get_cell q (.bool false)) early p a
  refine ⟨fun bad => ?_,?_,?_⟩
  · obtain ⟨_,_,e⟩ := (step _).mp bad; cases e
  · obtain ⟨r,m⟩ := a.ready (Heap.cell q (.bool false))
    exact ⟨_,(step _).mpr ⟨r,m,rfl⟩⟩
  · intro y u
    obtain ⟨r,_,eq⟩ := (step _).mp u
    cases Option.some.inj eq
    refine ⟨rfl,decide (r = p),q,rfl,?_⟩
    by_cases same : r = p <;> simp [same,Heap.cell]

/-- At the flag-only footprint both singleton answers are possible,
and hence so is their union. No result set can be specified by a
single exact atom uniformly in the policy. -/
theorem flag_reach {p q : Loc} (ne : p ≠ q) (early : Bool) :
    Reach (AtRow (.loc q,Heap.cell q (.bool false))) (withParam (notify early) (.loc p)) =
      Upper (UnitAtom fun h => ∃ b, pt (.loc q) (.bool b) h) := by
  apply (reach_upper_iff (flag_spec p q early)
    (by rw [AtRow,fusion_atom]; exact fun _ u => u)).mpr
  rintro ⟨v,h⟩ ⟨eq,b,t⟩
  change v = .unit at eq
  rw [pt_loc] at t
  change h = Heap.cell q (.bool b) at t
  subst v h
  obtain ⟨r,out⟩ := InfiniteLoc.fresh [p,q]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at out
  apply reach_point_iff.mpr
  have single (s : Loc) (d : s ≠ q) (z) :
      withParam (notify early) (.loc p) (.loc q,Heap.cell q (.bool false))
          (prefer fun _ => s) z ↔
        z = some (.unit,Heap.cell q (.bool (decide (s = p)))) := by
    have room : (Heap.cell q (.bool false)).get s = none := Heap.get_other Heap.emp _ d
    rw [armed (Heap.get_cell ..)]
    simp only [prefer_free (pick := fun _ => s) room,exists_eq_left]
    by_cases same : s = p <;> simp [same,Heap.cell]
  cases b
  · exact ⟨prefer (fun _ => r),by simpa [out.1] using single r out.2⟩
  · exact ⟨prefer (fun _ => p),by simpa using single p ne⟩

theorem flag_no_atom {p q : Loc} (ne : p ≠ q) (early : Bool) (φ : Value Loc → HProp Loc) :
    ¬ Triple (AtRow (.loc q,Heap.cell q (.bool false))) (withParam (notify early) (.loc p))
      (Atom φ) := by
  intro t
  have all := reach_le t
  rw [flag_reach ne] at all
  have one (b : Bool) : Atom φ (Group.one (.unit,Heap.cell q (.bool b))) :=
    all (upper_atom.mpr (by rintro _ rfl; exact ⟨rfl,b,q,rfl,rfl⟩))
  have eq : (Value.unit,Heap.cell q (.bool false)) = (.unit,Heap.cell q (.bool true)) :=
    (one true _).mpr ((one false _).mp rfl)
  have clash := congrArg (fun x : Row Loc => x.2.get q) eq
  simp at clash


/-- A single ordinary public comparison for any proposed replacement.
Both programs are passed the very same saved pointer and flag argument. -/
theorem comparison (p : Loc) (u : Var → Var → Expr Loc) :
    Refines (withParam u (.loc p)) (withParam (notify true) (.loc p)) ↔
    Triple (Upper (Atom fun v h => ∃ w, pt (.loc p) w h ∨ pt v w h))
      (withParam (fun a x => choose (pair (bool false) (u a x))
        (choose unit (pair (bool true) (notify true a x)))) (.loc p)) sameReplies := by
  have choice (u v : Var → Var → Expr Loc) :
      withParam (fun a x => choose (u a x) (v a x)) (.loc p) =
        either (withParam u (.loc p)) (withParam v (.loc p)) := by
    funext x a z; apply propext; apply exists_congr; intro i; cases i <;> rfl
  have pair' (b : Bool) (u : Var → Var → Expr Loc) :
      withParam (fun a x => pair (bool b) (u a x)) (.loc p) =
        withParam u (.loc p) ;; CSL.ret (.pair (.bool b)) := by
    funext x
    unfold withParam pair HeapLang.bool input
    dsimp only
    simp only [Raw.binary,Raw.let_val,Raw.let_run]
    rfl
  have skip : withParam (fun _ _ => unit) (.loc p) = constVal .unit := rfl
  rw [choice,choice,pair',pair',skip]
  rw [compare_on_upper (φ := fun v h => ∃ w, pt (.loc p) w h ∨ pt v w h)
    (fun x m => ((minimal_iff p x.1 x.2).mpr m).1)]
  rw [refines_on_footprints (withParam_prog _ _) (withParam_prog _ _)]
  simp only [minimal_iff,row]
  exact ⟨fun t x => t x.1 x.2,fun t v h => t (v,h)⟩

end
end CSL.Notification
