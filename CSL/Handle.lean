import CSL.Admission
import CSL.HeapSyntax
import CSL.Opacity

/-! Optional ownership. Unit requests a new handle. Any other token can
be forwarded without transferring any cell. Which clients can observe
the policy used to issue the fresh handle? -/
namespace CSL.Handle
noncomputable section
open HeapLang Classical
variable {Loc : Type} [InfiniteLoc Loc] {k : Comp Loc} {Q : Ctx Loc} {A : Value Loc → Prop}

def issue (x : Var) : Expr Loc := [heap| if: x = #() then ref #() else x]

/-- A forwarded token brings no ownership. A fresh token owns its cell.
The two possibilities can contain the very same address value. -/
def handle (A : Value Loc → Prop) (v : Value Loc) : HProp Loc := fun h =>
  (A v ∧ v ≠ .unit ∧ emp h) ∨ pt v .unit h

theorem issue_new : fromInput (issue (Loc := Loc)) (.unit,Heap.emp) = alloc .unit (.unit,Heap.emp) := by
  let v := Value.unit (Loc := Loc)
  change (Raw.ifThenElse (Raw.equal (Raw.val v) (Raw.val v))
    (Raw.ref (Raw.val v)) (Raw.val v)).run (v,Heap.emp) = _
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  simp [v]

theorem issue_old {v : Value Loc} (ne : v ≠ .unit) :
    fromInput issue (v,Heap.emp) = pure (v,Heap.emp) := by
  change (Raw.ifThenElse (Raw.equal (Raw.val v) (Raw.val .unit))
    (Raw.ref (Raw.val .unit)) (Raw.val v)).run (v,Heap.emp) = _
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  simp [ne]
  rfl

theorem issue_contract (A : Value Loc → Prop) :
    Triple (Upper (Atom fun v h => A v ∧ emp h)) (fromInput issue) (Upper (Atom (handle A))) := by
  apply (triple_from_upper_iff (by rw [fusion_upper_atom]; exact fun _ h => h)).mpr
  rintro ⟨v,h⟩ e a
  obtain ⟨admitted,empty⟩ := e
  change h = Heap.emp at empty
  subst h
  by_cases b : v = .unit
  · subst v
    obtain ⟨r,t,q⟩ := (Triple.alloc (Value.unit (Loc := Loc)) .unit).test a
      (.unit,Heap.emp) (fun _ => Iff.rfl)
    rw [issue_new]
    exact ⟨r,t,upper_atom.mpr (fun _ u => .inr (upper_atom.mp q u))⟩
  · rw [issue_old b]
    refine ⟨Group.one (v,Heap.emp),⟨(by intro h; cases h),fun y => ?_⟩,?_⟩
    · exact (Option.some.injEq ..).to_iff
    · apply upper_atom.mpr; rintro _ rfl; exact .inl ⟨admitted,b,rfl⟩

/-- Force the initial offer without changing the policy seen by any
program running beside the freshly issued cell. -/
theorem offer (p : Loc) (a : Allocator Loc) :
    ∃ b : Allocator Loc, (∀ q, b.offers Heap.emp q ↔ q = p) ∧
      b.down (Heap.cell p .unit) = a.down (Heap.cell p .unit) := by
  let b : Allocator Loc :=
    { offers := fun h => if h = Heap.emp then fun q => q = p else a.offers h
      ready := by
        intro h; split
        · exact ⟨p,rfl⟩
        · exact a.ready h
      clear := by
        intro h q
        split
        · next e => subst h; exact fun _ => rfl
        · exact fun m => a.clear m }
  have fields (u v : Allocator Loc) (e : u.offers = v.offers) : u = v := by
    cases u; cases v; congr
  refine ⟨b,by intro q; simp [b],fields _ _ ?_⟩
  funext h
  have nonempty : h.join (Heap.cell p .unit) ≠ Heap.emp := by
    intro bad
    have e : (h.join (Heap.cell p .unit)).get p = none := by rw [bad]; rfl
    simp at e
  simp [Allocator.down,b,nonempty]

private theorem issue_at {p : Loc} {b : Allocator Loc}
    (only : ∀ q, b.offers Heap.emp q ↔ q = p) :
    fromInput issue (.unit,Heap.emp) b = pure (.loc p,Heap.cell p .unit) := by
  rw [issue_new]
  funext z; apply propext
  simp [alloc,only,Heap.cell]

/-- A client safe on the forwarded bare locations must also be safe
on every candidate location without a cell. This can follow either from
admitting every address or from invariance of the code under renaming. -/
theorem issue_iff (t : Prog k) (new : A .unit)
    (cover : (∀ p, A (.loc p) → ∀ a, ¬ k (.loc p,Heap.emp) a none) →
      ∀ p a, ¬ k (.loc p,Heap.emp) a none) :
    Triple (Upper (Atom fun v h => A v ∧ emp h)) (fromInput issue ;; k) Q ↔
      Triple (Upper (Atom (handle A))) k Q := by
  refine ⟨?_,fun u => (issue_contract A).bind u⟩
  intro spec
  have pre {v} (m : A v) :
      Upper (Atom (Loc := Loc) fun v h => A v ∧ emp h) (Group.one (v,Heap.emp)) :=
    upper_atom.mpr (by rintro _ rfl; exact ⟨m,rfl⟩)
  have bare (p : Loc) (ok : A (.loc p)) (a) : ¬ k (.loc p,Heap.emp) a none := by
    obtain ⟨_,g,_⟩ := spec.test a _ (pre ok)
    exact fun bad => g.safe (seq_fault.mpr
      (.inr ⟨(.loc p,Heap.emp),by rw [issue_old (by simp)]; rfl,bad⟩))
  apply spec.admit_upper (by rw [fusion_upper_atom]; exact fun _ m => m)
  rintro ⟨v,h⟩ m a
  change handle A v h at m
  rcases m with ⟨ok,ne,e⟩|⟨p,rfl,rfl⟩
  · change h = Heap.emp at e
    subst h
    refine ⟨_,a,pre ok,?_⟩
    rw [seq,extend_apply,issue_old ne]
    change (pure (v,Heap.emp) >>= fun x => k x a) = _
    rw [pure_bind]
  · obtain ⟨b,only,eq⟩ := offer p a
    refine ⟨_,b,pre new,?_⟩
    rw [seq,extend_apply,issue_at only,pure_bind]
    let x : Row Loc := (.loc p,Heap.emp)
    let d := Heap.cell p (Value.unit (Loc := Loc))
    have safe (c : Allocator Loc) : ¬ k x c none := cover bare p c
    have f (c : Allocator Loc) := t.local_map c x d (Heap.emp_disj d) (safe _)
    have same : k (attach x d) b = k (attach x d) a := by
      rw [f b,f a,show b.down d = a.down d from eq]
    simpa [attach,x,d] using same

/-- A direct instance which permits arbitrary old tokens, including
every dangling location. No restriction on postconditions. -/
theorem issue_any (t : Prog k) :
    Triple (Upper (Atom fun _ => emp)) (fromInput issue ;; k) Q ↔
      Triple (Upper (Atom fun v h => (v ≠ .unit ∧ emp h) ∨ pt v .unit h)) k Q := by
  have e : handle (fun _ : Value Loc => True) =
      (fun v h => (v ≠ .unit ∧ emp h) ∨ pt v .unit h) := by
    funext v h; simp [handle]
  simpa only [true_and,e] using
    (issue_iff (Q := Q) (A := fun _ => True) t trivial (fun h p => h p trivial))

/-- Every visible group allowed by this contract really occurs. No
claim is made about the placement of its rows in policy components. -/
theorem issue_reach (new : A .unit) :
    Reach (Upper (Atom fun v h => A v ∧ emp h)) (fromInput issue) = Upper (Atom (handle A)) := by
  let P : Ctx Loc := Upper (Atom fun v h => A v ∧ emp h)
  let f := fromInput (issue (Loc := Loc))
  have eq : (f ;; CSL.ret id) = f := by
    funext x; change (f x >>= pure) = f x; exact bind_pure _
  have ok : Triple P f (Reach P f) :=
    triple_iff_reach.mpr ⟨(issue_contract A).weaken (fun _ _ => trivial),fun _ h => h⟩
  have h : Triple (Upper (Atom (handle A))) (CSL.ret id) (Reach P f) := by
    apply (issue_iff (.ret id) new (by intro _ p a e; cases e)).mp
    exact show Triple P (f ;; CSL.ret id) (Reach P f) from eq.symm ▸ ok
  funext r
  refine propext ⟨fun m => reach_le (issue_contract A) m,?_⟩
  intro m
  have u := h _ ⟨r,spread_sees r,m⟩
  have e : extend (CSL.ret id) (spread r) = spread r := by
    change (spread r >>= pure) = spread r; rw [bind_pure]
  rw [e] at u
  exact (sat_iff (spread_sees r) _).mp u

end
end CSL.Handle
