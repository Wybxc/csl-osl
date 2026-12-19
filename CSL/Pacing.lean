import CSL.Counter
import CSL.ReceiptCases
import CSL.Gate

/-! A service issues a retry delay together with its decision. Wait for
that many steps locally, then register the original request. An unfolding
that runs out of fuel has no outcome. It never fabricates a failure reply. -/
namespace CSL.Receipt
noncomputable section
open HeapLang Counter
variable {Loc : Type} [InfiniteLoc Loc]

/-- The returned receipt is saved across a temporary countdown. -/
def pace (timer : Var → Expr Loc) (out : Var) : Expr Loc :=
  [heap| let: p := ref (Fst out) in {invoke timer (var p)} ;; Free p ;; out]

def delayed (k timer : Var → Expr Loc) (x : Var) : Expr Loc :=
  invoke (pace timer) (k x)

theorem delayed_code (k timer : Var → Expr Loc) :
    fromInput (delayed k timer) = fromInput k ;; fromInput (pace timer) := rfl

private theorem pace_entry (timer : Var → Expr Loc) (n : Nat) (b : Bool) (h : Heap Loc) :
    fromInput (pace timer) (entry n b,h) =
      (alloc (.int n) ;; input (fun p =>
        fromInput timer ;; (CSL.free p ;; constVal (entry n b)))) (entry n b,h) := by
  change (Raw.letIn (Raw.ref (Raw.project true (Raw.val (entry n b)))) fun p =>
    Raw.letIn (Raw.call (fromInput timer) (fromInput_prog timer) (Raw.val p)) fun _ =>
      Raw.letIn (Raw.release (Raw.val p)) fun _ => Raw.val (entry n b)).run _ = _
  simp only [entry,Raw.project_pair,↓reduceIte,Raw.let_run,Raw.ref_val,Raw.call_val,Raw.free_val]
  rfl

/-- There is no read through a freed pointer. The first projection is
an integer, and the caller's heap is restored at every normal exit. -/
private theorem pace_eval (timer : Var → Expr Loc) (n : Nat) (b : Bool)
    (h : Heap Loc) (a : Allocator Loc) (z) (live : Prop)
    (clock : ∀ p w, fromInput timer (.loc p,h.put p (some (.int n))) a w ↔
      live ∧ w = some (.unit,h.put p (some (.int 0)))) :
    fromInput (pace timer) (entry n b,h) a z ↔ live ∧ z = some (entry n b,h) := by
  have one (p) (m : a.offers h p) :
      (fromInput timer ;; (CSL.free (.loc p) ;; constVal (entry n b)))
        (.loc p,h.put p (some (.int n))) a z ↔ live ∧ z = some (entry n b,h) := by
    have done (w) : CSL.free (.loc p) (.unit,h.put p (some (.int 0))) a w ↔
        w = some (.unit,h) := by
      rw [CSL.free,access_hit (Heap.get_put ..)]
      simp [Heap.put_same (a.clear m)]
    have last (u) : (CSL.free (.loc p) ;; constVal (entry n b))
        (.unit,h.put p (some (.int 0))) a u ↔ u = some (entry n b,h) :=
      (seq_single _ done u).trans Iff.rfl
    rw [seq,extend_apply,Outcome.bind_mem]
    constructor
    · rintro (⟨_,bad⟩ | ⟨y,g,q⟩)
      · have e := ((clock p _).mp bad).2; contradiction
      obtain ⟨u,e⟩ := (clock p _).mp g
      cases Option.some.inj e
      exact ⟨u,(last _).mp q⟩
    · rintro ⟨u,g⟩
      exact .inr ⟨_,(clock p _).mpr ⟨u,rfl⟩,(last _).mpr g⟩
  rw [pace_entry,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨y,⟨p,w,u⟩,g⟩)
    · contradiction
    cases Option.some.inj u
    exact (one p w).mp g
  · intro u
    obtain ⟨p,w⟩ := a.ready h
    exact .inr ⟨_,⟨p,w,rfl⟩,(one p w).mpr u⟩

theorem pace_full (n : Nat) (b : Bool) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (pace (fun p => whileDo (positive p) (spend p))) (entry n b,h) a z ↔
      z = some (entry n b,h) := by
  refine (pace_eval _ n b h a z True ?_).trans (true_and _).to_iff
  intro p w
  rw [true_and]
  have q := countdown_full n (Heap.get_put h p (some (.int n))) a w
  simpa only [positive,spend,Heap.put_put] using q

/-- Every finite approximation is a filter on well-formed receipts. -/
theorem pace_finite (m n : Nat) (b : Bool) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (pace (fun p => unroll (positive p) (spend p) m)) (entry n b,h) a z ↔
      n < m ∧ z = some (entry n b,h) := by
  apply pace_eval
  intro p w
  rw [countdown n m (Heap.get_put ..),Heap.put_put]
  rfl

variable {k : Var → Expr Loc}

/-- Waiting for the issued delay preserves the original service contract.
The number itself may be unbounded. -/
theorem Service.delayed (u : Service (fromInput k)) :
    Service (fromInput (Receipt.delayed k (fun p => whileDo (positive p) (spend p)))) where
  program := fromInput_prog _
  offer := by
    intro n
    rw [delayed_code]
    apply (u.offer n).bind
    apply (Triple.identity _).congr
    intro r h x m
    obtain ⟨b,⟨i,e⟩,_⟩ := upper_atom.mp ((replies_iff ..).mp h).1 m
    obtain ⟨v,f⟩ := x
    change v = entry i b at e; subst v
    funext a z
    exact propext (pace_full i b f a z).symm

/-- One outer test is spent checking zero, so the cutoff is strict. -/
def early (m : Nat) : Value Loc → HProp Loc :=
  fun v _ => ∃ i : Nat, i < m ∧ ∃ b, v = entry i b

private theorem early_entry (n m : Nat) (b : Bool) (h : Heap Loc) :
    early m (entry n b) h ↔ n < m := by
  constructor
  · rintro ⟨i,lt,d,e⟩
    have eq : n = i := by
      have g : (n : Int) = i := Value.int.inj (Value.pair.inj e).1
      omega
    exact eq.symm ▸ lt
  · exact fun lt => ⟨_,lt,b,rfl⟩

private theorem pace_filter (m : Nat) (x : Row Loc)
    (h : row (fun v f => ∃ b, reports emp b v f) x) (a : Allocator Loc) (z) :
    fromInput (pace (fun p => unroll (positive p) (spend p) m)) x a z ↔
      row (early m) x ∧ z = some x := by
  obtain ⟨v,f⟩ := x
  obtain ⟨b,⟨n,rfl⟩,_⟩ := h
  rw [pace_finite]
  exact and_congr (early_entry _ _ _ _).symm Iff.rfl

/-- This uses the existing Conditioning action on the complete slice.
There is no requirement that every serial number fit the cutoff. -/
theorem Service.delayed_iff (u : Service (fromInput k)) (n m : Nat) (Q : Ctx Loc) :
    Triple (AtRow (request n,Heap.emp))
      (fromInput (Receipt.delayed k (fun p => unroll (positive p) (spend p) m))) Q ↔
    Triple (AtRow (request n,Heap.emp)) (fromInput k)
      (Selected (fun v f => ∃ b, reports emp b v f) (early m) Q) := by
  rw [delayed_code,bind_select_iff (pace_filter m)]
  exact (and_iff_right ((u.offer n).weaken fun _ h => ((replies_iff ..).mp h).1)).symm

/-- A finite list per decision suffices at any fixed request. The
witness number and the resulting branch may depend on the policy. -/
theorem Service.finite_numbers (u : Service (fromInput k)) (n : Nat) (b : Bool) :
    ∃ is : List Nat, ∀ a, ∃ i ∈ is,
      fromInput k (request n,Heap.emp) a (some (entry i b,Heap.emp)) := by
  let q (i : Nat) : Value Loc → HProp Loc := fun v h => (v,h) = (entry i b,Heap.emp)
  have stable : Renaming.Supported (fun s => ∀ i y, row (q i) (s.onRow y) → row (q i) y) := by
    refine ⟨[],fun s _ i y h => ?_⟩
    change s.onRow y = (entry i b,Heap.emp) at h
    have keep : s.onRow (entry i b,Heap.emp) = (entry i b,Heap.emp) := by
      simp [Renaming.onRow,entry]
    exact (s.row_row y).symm.trans ((congrArg s.onRow h).trans keep)
  have hit (a : Allocator Loc) : ∃ i y, fromInput k (request n,Heap.emp) a (some y) ∧ row (q i) y := by
    obtain ⟨r,h,t⟩ := (u.offer n).test a _ (fun _ => Iff.rfl)
    obtain ⟨y,g,⟨i,e⟩,f⟩ := lower_upper_atom.mp (((replies_iff ..).mp t).2 b)
    exact ⟨i,y,(h.mem y).mpr g,Prod.ext e f⟩
  obtain ⟨is,g⟩ := finite_answers (request n,Heap.emp) (fun _ => k) q stable hit
  refine ⟨is,fun a => ?_⟩
  obtain ⟨i,m,y,d,e⟩ := g a
  change y = (entry i b,Heap.emp) at e
  exact ⟨i,m,e ▸ d⟩

/-- A single cut is chosen before the visible group or the policy.
It can depend on the library and the request. -/
theorem Service.finite_slice (u : Service (fromInput k)) (n : Nat) :
    ∃ m, Triple (AtRow (request n,Heap.emp)) (fromInput k)
      (Selected (fun v f => ∃ b, reports emp b v f) (early m) (replies emp)) := by
  obtain ⟨yes,pos⟩ := u.finite_numbers n true
  obtain ⟨no,neg⟩ := u.finite_numbers n false
  obtain ⟨l,bound⟩ := finite_bound (yes ++ no)
  let m := l + 1
  refine ⟨m,?_⟩
  rintro X ⟨r,h,p⟩
  obtain ⟨a,source⟩ := origin h ((p (request n,Heap.emp)).mpr rfl)
  obtain ⟨s,g,t⟩ := (u.offer n).run h p
  have hit (b : Bool) : ∃ y, s.has y ∧ row (early m) y ∧ row (reports emp b) y := by
    have pick : ∃ i ∈ yes ++ no,
        fromInput k (request n,Heap.emp) a (some (entry i b,Heap.emp)) := by
      cases b
      · obtain ⟨i,w,e⟩ := neg a
        exact ⟨i,List.mem_append_right _ w,e⟩
      · obtain ⟨i,w,e⟩ := pos a
        exact ⟨i,List.mem_append_left _ w,e⟩
    obtain ⟨i,w,e⟩ := pick
    exact ⟨_,(exit_iff g _).mpr ⟨a,_,source,e⟩,⟨i,Nat.lt_succ_of_le (bound i w),b,rfl⟩,⟨i,rfl⟩,rfl⟩
  have upper := ((replies_iff ..).mp t).1
  obtain ⟨y,d,j,_⟩ := hit true
  refine ⟨s,g,upper,lower_upper_atom.mpr ⟨y,d,j⟩,fun w ew => (replies_iff ..).mpr ?_⟩
  refine ⟨upper_atom.mpr (fun x f => upper_atom.mp upper ((ew x).mp f).1),fun b => ?_⟩
  obtain ⟨x,q,v,z⟩ := hit b
  exact lower_upper_atom.mpr ⟨x,(ew x).mpr ⟨q,v⟩,z⟩

/-- The same depth handles every ledger, prior content and background.
The proof uses the finite-slice contract before applying either frame. -/
theorem Service.paced_client (u : Service (fromInput k)) (n : Nat) :
    ∃ m, ∀ (j : Loc) (old : Value Loc) (R : HCtx Loc),
      Triple (Sep (AtRow (before j old n)) R)
        (Receipt.client (Receipt.delayed k (fun p => unroll (positive p) (spend p) m)) j)
        (Sep (logged j n) R) := by
  obtain ⟨m,s⟩ := u.finite_slice n
  have offer := (u.delayed_iff n m (replies emp)).mpr s
  refine ⟨m,fun j old R => ?_⟩
  have full := client_at (fromInput_prog _) offer j old
  rw [← client_eq] at full
  exact full.independent (withParam_prog _ _) (tight_atom _) R

theorem Service.full_client (u : Service (fromInput k)) (n : Nat)
    (j : Loc) (old : Value Loc) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R)
      (Receipt.client (Receipt.delayed k (fun p => whileDo (positive p) (spend p))) j)
      (Sep (logged j n) R) := by
  rw [client_eq]
  exact u.delayed.isolated j old n R

end
end CSL.Receipt
