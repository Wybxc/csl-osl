import CSL.Cut
import CSL.Steps
import CSL.Witness

/-! A restored heap permits a repeated pointer experiment under the same
policy. The only observation of fresh identities is equality. -/
namespace CSL.Requery
noncomputable section
open HeapLang Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- Keep q live while testing whether the freed p is reused. -/
def probe : Expr Loc :=
  [heap| let: p := ref #() in
    let: q := ref #() in
    Free p ;; let: r := ref #() in
    Free r ;; Free q ;; r = p]

private def mark (h : Heap Loc) (p : Loc) := h.put p (some .unit)

/-- A possible answer under this fixed policy. -/
def reuse (a : Allocator Loc) (h : Heap Loc) (b : Bool) :=
  ∃ p q r, a.offers h p ∧ a.offers (mark h p) q ∧ a.offers (mark h q) r ∧
    decide (r = p) = b

theorem reuse_live (a : Allocator Loc) (h : Heap Loc) : ∃ b, reuse a h b := by
  obtain ⟨p,u⟩ := a.ready h
  obtain ⟨q,v⟩ := a.ready (mark h p)
  obtain ⟨r,w⟩ := a.ready (mark h q)
  exact ⟨_,p,q,r,u,v,w,rfl⟩

private theorem fresh_other {p q : Loc} {h : Heap Loc} (d : (mark h p).get q = none) :
    q ≠ p ∧ h.get q = none := by
  have ne : q ≠ p := by rintro rfl; simp [mark] at d
  exact ⟨ne,(Heap.get_other _ _ ne).symm.trans d⟩

private theorem pop {h : Heap Loc} {p : Loc} (d : h.get p = none)
    (v : Value Loc) (a : Allocator Loc) (z) :
    CSL.free (.loc p) (v,mark h p) a z ↔ z = some (.unit,h) := by
  rw [CSL.free,access_hit (show (mark h p).get p = some .unit from Heap.get_put ..)]
  simp [mark,Heap.put_same d]

private theorem first_pop {h : Heap Loc} {p q : Loc} (d : h.get p = none)
    (e : q ≠ p) (v : Value Loc) (a : Allocator Loc) (z) :
    CSL.free (.loc p) (v,mark (mark h p) q) a z ↔ z = some (.unit,mark h q) := by
  have swap : mark (mark h p) q = mark (mark h q) p := by
    apply Heap.ext; intro r
    by_cases f : r = p
    · subst r; simp [mark,Heap.get_other _ _ e.symm]
    by_cases g : r = q
    · subst r; simp [mark,Heap.get_other _ _ e]
    simp only [mark,Heap.get_other _ _ f,Heap.get_other _ _ g]
  rw [swap]
  exact pop ((Heap.get_other _ _ e.symm).trans d) _ _ _

private theorem next (k : Value Loc → Comp Loc) (v : Value Loc) (h : Heap Loc)
    (a : Allocator Loc) (z) :
    (alloc .unit ;; input k) (v,h) a z ↔
      ∃ p, a.offers h p ∧ k (.loc p) (.loc p,mark h p) a z := by
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨p,hp,e⟩,t⟩)
    · contradiction
    · cases Option.some.inj e; exact ⟨p,hp,t⟩
  · rintro ⟨p,hp,t⟩; exact .inr ⟨_,⟨p,hp,rfl⟩,t⟩

private theorem core :
    (probe (Loc := Loc)).run = (alloc .unit ;; input fun p =>
      alloc .unit ;; input fun q => CSL.free p ;; (alloc .unit ;; input fun r =>
        CSL.free r ;; (CSL.free q ;; constVal (.bool (decide (r = p)))))) := by
  let cell : Raw.Expr Loc := Raw.ref (Raw.val .unit)
  change (Raw.letIn cell fun p => Raw.letIn cell fun q =>
    Raw.letIn (Raw.release (Raw.val p)) fun _ => Raw.letIn cell fun r =>
      Raw.letIn (Raw.release (Raw.val r)) fun _ =>
        Raw.letIn (Raw.release (Raw.val q)) fun _ => Raw.equal (Raw.val r) (Raw.val p)).run = _
  simp only [cell,Raw.equal,Raw.binary_val,Raw.let_run,Raw.ref_val,Raw.free_val]
  rfl

theorem probe_eval (x : Row Loc) (a : Allocator Loc) (z) :
    probe.run x a z ↔ ∃ b, reuse a x.2 b ∧ z = some (.bool b,x.2) := by
  obtain ⟨v,h⟩ := x
  rw [core,next]
  have t (p q : Loc) (u : a.offers h p) (w : a.offers (mark h p) q) :
      (CSL.free (.loc p) ;; (alloc .unit ;; input fun r =>
        CSL.free r ;; (CSL.free (.loc q) ;; constVal (.bool (decide (r = .loc p))))))
          (.loc q,mark (mark h p) q) a z ↔
        ∃ r, a.offers (mark h q) r ∧ z = some (.bool (decide (r = p)),h) := by
    obtain ⟨ne,e⟩ := fresh_other (a.clear w)
    rw [seq_single _ (first_pop (a.clear u) ne _ a),next]
    apply exists_congr; intro r
    apply and_congr_right; intro j
    rw [seq_single _ (pop (a.clear j) _ a),seq_single _ (pop e _ a)]
    have eq : decide (Value.loc r = .loc p) = decide (r = p) := by
      apply Bool.eq_iff_iff.mpr; simp
    rw [eq]; rfl
  constructor
  · rintro ⟨p,u,w⟩
    obtain ⟨q,d,g⟩ := (next ..).mp w
    obtain ⟨r,j,k⟩ := (t p q u d).mp g
    exact ⟨_,⟨p,q,r,u,d,j,rfl⟩,k⟩
  · rintro ⟨_,⟨p,q,r,u,d,j,rfl⟩,k⟩
    exact ⟨p,u,(next ..).mpr ⟨q,d,(t p q u d).mpr ⟨r,j,k⟩⟩⟩

/-- There is a total policy for either answer on every finite heap.
The three lookups are at different heaps. -/
theorem realize (h : Heap Loc) (b : Bool) : ∃ a, ∀ d, reuse a h d ↔ d = b := by
  obtain ⟨p,hp⟩ := h.fresh
  obtain ⟨q,hq⟩ := (mark h p).fresh
  obtain ⟨r,hr⟩ := (mark (mark h p) q).fresh
  obtain ⟨qp,qh⟩ := fresh_other hq
  obtain ⟨rq,rp'⟩ := fresh_other hr
  obtain ⟨rp,rh⟩ := fresh_other rp'
  have pq : (mark h q).get p = none := (Heap.get_other _ _ qp.symm).trans hp
  let last := if b then p else r
  have clear : (mark h q).get last = none := by
    unfold last; split
    · exact pq
    · exact (Heap.get_other _ _ rq).trans rh
  let pick : Heap Loc → Loc := fun g =>
    if g.get p = none then (if g.get q = none then p else last) else q
  have i : pick h = p := by simp [pick,hp,qh]
  have j : pick (mark h p) = q := by simp [pick,mark]
  have k : pick (mark h q) = last := by
    have g : (mark h q).get q = some .unit := Heap.get_put ..
    simp [pick,pq,g]
  have u (w) : (prefer pick).offers h w ↔ w = p := by
    rw [prefer_free (by rw [i]; exact hp),i]
  have v (w) : (prefer pick).offers (mark h p) w ↔ w = q := by
    rw [prefer_free (by rw [j]; exact hq),j]
  have t (w) : (prefer pick).offers (mark h q) w ↔ w = last := by
    rw [prefer_free (by rw [k]; exact clear),k]
  have eq : decide (last = p) = b := by cases b <;> simp [last,rp]
  refine ⟨prefer pick,fun d => ?_⟩
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,m⟩
    rw [(u _).mp hx] at hy m
    rw [(v _).mp hy] at hz
    rw [(t _).mp hz,eq] at m
    exact m.symm
  · rintro rfl
    exact ⟨p,q,last,(u _).mpr rfl,(v _).mpr rfl,(t _).mpr rfl,eq⟩

theorem reuse_all (h : Heap Loc) (b : Bool) : reuse .allFree h b := by
  obtain ⟨a,u⟩ := realize h b
  obtain ⟨p,q,r,e,f,g,k⟩ := (u b).mpr rfl
  exact ⟨p,q,r,a.clear e,a.clear f,a.clear g,k⟩

def query (invert : Bool) : Comp Loc :=
  ([heap| {probe} = {bool (!invert)}] : Expr Loc).run

def compareAgain : Comp Loc := fromInput fun x => [heap| {probe} = x]

theorem query_prog (i : Bool) : Prog (query (Loc := Loc) i) := Expr.program _
theorem compare_prog : Prog (compareAgain (Loc := Loc)) := fromInput_prog _

/-- The entire distinguishing client also has a lexical expression. -/
theorem client_code (i : Bool) :
    ([heap| let: x := ({probe} = {bool (!i)}) in {probe} = x] : Expr Loc).run =
      query i ;; compareAgain := rfl

private theorem observe_probe (w : Value Loc) (x : Row Loc) (a : Allocator Loc) (z) :
    (Raw.equal (probe.eval 0 (fun _ => .unit)) (Raw.val w)).run x a z ↔
      ∃ b, reuse a x.2 b ∧ z = some (.bool (decide (Value.bool b = w)),x.2) := by
  unfold Raw.equal Raw.binary
  rw [Raw.let_val,Raw.let_run,seq,extend_apply,Outcome.bind_mem]
  change ((z = none ∧ probe.run x a none) ∨
    ∃ y, probe.run x a (some y) ∧ z = some (.bool (decide (y.1 = w)),y.2)) ↔ _
  constructor
  · rintro (⟨_,bad⟩|⟨_,h,t⟩)
    · obtain ⟨_,_,e⟩ := (probe_eval ..).mp bad; contradiction
    · obtain ⟨b,u,e⟩ := (probe_eval ..).mp h
      cases Option.some.inj e; exact ⟨b,u,t⟩
  · rintro ⟨b,u,t⟩; exact .inr ⟨_,(probe_eval ..).mpr ⟨b,u,rfl⟩,t⟩

theorem compare_eval (x : Row Loc) (a : Allocator Loc) (z) :
    compareAgain x a z ↔
      ∃ b, reuse a x.2 b ∧ z = some (.bool (decide (Value.bool b = x.1)),x.2) :=
  observe_probe x.1 x a z

theorem query_eval (i : Bool) (x : Row Loc) (a : Allocator Loc) (z) :
    query i x a z ↔ ∃ b, reuse a x.2 b ∧ z = some (.bool (if i then !b else b),x.2) := by
  have eq (b : Bool) : decide (Value.bool (Loc := Loc) b = .bool (!i)) =
      (if i then !b else b) := by
    apply Bool.eq_iff_iff.mpr; cases b <;> cases i <;> simp
  have t := observe_probe (.bool (!i)) x a z
  simp only [eq] at t; exact t

theorem query_replay (i j : Bool) : Replay (query (Loc := Loc) i) (query j) := by
  intro x a
  obtain ⟨p,hp⟩ := reuse_live a x.2
  refine ⟨?_,⟨_,(query_eval ..).mpr ⟨p,hp,rfl⟩⟩,?_⟩
  · intro e; obtain ⟨_,_,k⟩ := (query_eval ..).mp e; contradiction
  · intro y hy
    obtain ⟨q,_,k⟩ := (query_eval ..).mp hy
    cases Option.some.inj k
    let d := if i then !q else q
    obtain ⟨b,e⟩ := realize x.2 (if j then !d else d)
    refine ⟨b,fun z => ?_⟩
    rw [query_eval]; simp only [e,exists_eq_left]
    cases j <;> simp [d]

/-- Equality of the entire single-call theory, for arbitrary heaps and
arbitrary assertions on the complete group. -/
theorem same_theory (P Q : Ctx Loc) (i j : Bool) :
    Triple P (query i) Q ↔ Triple P (query j) Q :=
  ⟨fun t => t.replay (query_replay j i),fun t => t.replay (query_replay i j)⟩

omit [InfiniteLoc Loc] in
@[simp] theorem bool_eq (x y : Bool) :
    decide (Value.bool (Loc := Loc) x = .bool y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr; simp

theorem twice (i : Bool) (x : Row Loc) (a : Allocator Loc) (z) :
    (query i ;; compareAgain) x a z ↔
      ∃ b d, reuse a x.2 b ∧ reuse a x.2 d ∧
        z = some (.bool (d == (if i then !b else b)),x.2) := by
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,k⟩|⟨_,m,h⟩)
    · obtain ⟨_,_,e⟩ := (query_eval ..).mp k; contradiction
    · obtain ⟨b,hb,e⟩ := (query_eval ..).mp m
      cases Option.some.inj e
      obtain ⟨d,hd,g⟩ := (compare_eval ..).mp h
      exact ⟨b,d,hb,hd,by simpa only [bool_eq] using g⟩
  · rintro ⟨b,d,hb,hd,rfl⟩
    refine .inr ⟨_,(query_eval ..).mpr ⟨b,hb,rfl⟩,(compare_eval ..).mpr ⟨d,hd,?_⟩⟩
    simp only [bool_eq]

/-- The counterexample does not use a dead branch or a fault. -/
theorem total_both (i : Bool) (x : Row Loc) (a : Allocator Loc) :
    (¬ (query i ;; compareAgain) x a none) ∧
    ∃ y, (query i ;; compareAgain) x a (some y) := by
  obtain ⟨p,hp⟩ := reuse_live a x.2
  refine ⟨?_,⟨_,(twice ..).mpr ⟨p,p,hp,hp,rfl⟩⟩⟩
  intro b; obtain ⟨_,_,_,_,eq⟩ := (twice ..).mp b; contradiction

def agrees (h : Heap Loc) : Ctx Loc :=
  Both (Upper (Atom (fun v f => ∃ b, (v,f) = (Value.bool b,h)))) (Lower (AtRow (Value.bool true,h)))

theorem client (x : Row Loc) :
    Triple (AtRow x) (query false ;; compareAgain) (agrees x.2) := by
  have bound : Triple (AtRow x) (query false ;; compareAgain)
      (Upper (Atom (fun v f => ∃ b, (v,f) = (Value.bool b,x.2)))) := by
    refine (Triple.each (p := fun v f => (v,f) = x) ?_).strengthen
      (fun r m => ⟨r,Group.incl_refl r,m⟩)
    intro y u a
    change y = x at u; subst y
    refine ⟨(total_both ..).1,(total_both ..).2,?_⟩
    intro y hy
    obtain ⟨p,q,_,_,e⟩ := (twice ..).mp hy
    exact ⟨_,Option.some.inj e⟩
  rintro X ⟨r,h,m⟩
  obtain ⟨s,l,u⟩ := bound.run h m
  obtain ⟨a,ha⟩ := origin h ((m x).mpr rfl)
  obtain ⟨p,hp⟩ := reuse_live a x.2
  refine ⟨s,l,u,lower_atRow.mpr ((exit_iff l _).mpr ⟨a,x,ha,?_⟩)⟩
  exact (twice ..).mpr ⟨p,p,hp,hp,by simp⟩

theorem switched_fails (x : Row Loc) :
    ¬ Triple (AtRow x) (query true ;; compareAgain) (agrees x.2) := by
  intro t
  obtain ⟨a,e⟩ := realize x.2 true
  obtain ⟨s,h,_,w⟩ := t.test a x (fun _ => Iff.rfl)
  have hy := lower_atRow.mp w
  obtain ⟨q,r,hq,hr,g⟩ := (twice ..).mp ((h.mem _).mpr hy)
  simp [(e _).mp hq,(e _).mp hr] at g

/-- Bind is sound. Its converse fails even with *arbitrary* public M. -/
theorem no_public_cut (x : Row Loc) :
    ¬ HasCut (AtRow x) (query false) compareAgain (agrees x.2) := by
  rintro ⟨M,t,u⟩
  exact switched_fails x (((same_theory _ _ false true).mp t).bind u)

theorem not_stable (x : Row Loc) :
    ¬ StableCut (AtRow x) (query false) compareAgain (agrees x.2) :=
  fun h => no_public_cut x (cut_iff.mpr ⟨client x,h⟩)

/-- Nor does reusing a policy force all its choices to be identical. -/
theorem can_mismatch (x : Row Loc) :
    (query false ;; compareAgain) x Allocator.allFree (some (Value.bool false,x.2)) := by
  exact (twice ..).mpr ⟨false,true,reuse_all _ _,reuse_all _ _,rfl⟩

end
end CSL.Requery
