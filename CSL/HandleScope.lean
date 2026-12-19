import CSL.Handle
import CSL.Scratch

/-! What changes when a client knows a fixed external value? Even
addresses nested inside pairs are observable by legal projections. -/
namespace CSL.Handle
noncomputable section
open HeapLang Classical
variable {Loc : Type} [InfiniteLoc Loc] {A : Value Loc → Prop} {k : Comp Loc}

/-- This makes no address literal. For a prescribed class, the test
uses equality, projections and conditionals on the two arguments.
At a location leaf it either tests equality or its negation. -/
theorem recognize (p : Loc) (v : Value Loc) :
    ∃ e : Expr Loc → Expr Loc → Expr Loc, ∀ (q : Loc) n ρ (a x : Expr Loc),
      a.eval n ρ = Raw.val v → x.eval n ρ = Raw.val (.loc q) →
      (e a x).eval n ρ = Raw.val (.bool (decide ((swap p q).act v = v))) := by
  induction v with
  | unit | int | bool =>
    refine ⟨fun _ _ => bool true,?_⟩
    intro q n ρ a x _ _
    simp [HeapLang.bool]
  | loc r =>
    by_cases b : r = p
    · subst r
      refine ⟨equal,?_⟩
      intro q n ρ a x u w
      simp only [equal,u,w,Raw.equal,Raw.binary_val]
      by_cases d : p = q
      · subst q; simp
      · simp [d,Ne.symm d]
    · refine ⟨fun a x => ifThenElse (equal a x) (bool false) (bool true),?_⟩
      intro q n ρ a x u w
      simp only [ifThenElse,equal,HeapLang.bool,u,w,Raw.equal,Raw.binary_val,Raw.if_bool]
      by_cases d : r = q
      · subst q; simp [swap,b,Ne.symm b]
      · simp [swap,b,d]
  | pair v w left right =>
    obtain ⟨f,h⟩ := left
    obtain ⟨g,m⟩ := right
    refine ⟨fun a x => ifThenElse (f (project true a) x) (g (project false a) x) (bool false),?_⟩
    intro q n ρ a x u z
    have l := h q n ρ (project true a) x (by simp [project,u]) z
    have r := m q n ρ (project false a) x (by simp [project,u]) z
    simp only [ifThenElse,HeapLang.bool,l,r,Raw.if_bool]
    by_cases d : (swap p q).act v = v <;> simp [d]

def recycle (x : Var) : Expr Loc :=
  [heap| Free x ;; let: y := ref #() in Free y ;; x = y]

theorem recycle_at (p : Loc) (a : Allocator Loc) (z) :
    fromInput recycle (.loc p,Heap.cell p .unit) a z ↔
      ∃ q, a.offers Heap.emp q ∧ z = some (.bool (decide (p = q)),Heap.emp) := by
  let v := Value.loc p
  let x : Row Loc := (v,Heap.cell p .unit)
  have drop (z) : CSL.free v x a z ↔ z = some (Value.unit,Heap.emp) := by
    rw [CSL.free,access_hit (Heap.get_cell p .unit)]
    simp [Heap.cell,Heap.put_same (Heap.get_emp p)]
  let R (y : Value Loc) := Value.bool (Loc := Loc) (decide (v = y))
  have code : fromInput recycle x =
      (CSL.free v ;; (alloc .unit ;; input fun y => CSL.free y ;; constVal (R y))) x := by
    change (Raw.letIn (Raw.release (Raw.val v)) fun _ =>
      Raw.letIn (Raw.ref (Raw.val .unit)) fun y =>
        Raw.letIn (Raw.release (Raw.val y)) fun _ => Raw.equal (Raw.val v) (Raw.val y)).run x = _
    simp only [Raw.equal,Raw.binary_val,Raw.let_run,Raw.ref_val,Raw.free_val]
    rfl
  change fromInput recycle x a z ↔ _
  rw [code,seq_single _ drop,alloc_free_eval]
  apply exists_congr; intro q
  have eq : decide (v = .loc q) = decide (p = q) := by apply Bool.eq_iff_iff.mpr; simp [v]
  simp only [R,eq]

/-- Successful reuse is always possible when the value and its cell
come from the first allocation on the same policy. -/
theorem new_reaches_true
    (hit : ∀ p (a : Allocator Loc), a.offers Heap.emp p →
      ¬ k (.loc p,Heap.cell p .unit) a none ∧
        k (.loc p,Heap.cell p .unit) a (some (.bool true,Heap.emp))) :
    Triple (UnitAtom emp) (fromInput issue ;; k) (Lower (AtRow (.bool true,Heap.emp))) := by
  rw [unit_emp,lower_point_iff]
  intro a
  obtain ⟨p,u⟩ := a.ready Heap.emp
  constructor
  · intro bad
    rcases seq_fault.mp bad with e|⟨x,m,v⟩
    · rw [issue_new] at e
      obtain ⟨_,_,e⟩ := e; contradiction
    · rw [issue_new] at m
      obtain ⟨q,w,e⟩ := m
      cases Option.some.inj e
      exact (hit q a w).1 v
  · apply seq_normal.mpr
    exact ⟨_,by rw [issue_new]; exact ⟨p,u,rfl⟩,(hit p a u).2⟩

theorem recycle_hit (p : Loc) (a : Allocator Loc) (m : a.offers Heap.emp p) :
    ¬ fromInput recycle (.loc p,Heap.cell p .unit) a none ∧
      fromInput recycle (.loc p,Heap.cell p .unit) a (some (.bool true,Heap.emp)) := by
  rw [recycle_at,recycle_at]
  exact ⟨by rintro ⟨_,_,e⟩; contradiction,⟨p,m,by simp⟩⟩

theorem recycle_miss (p : Loc) :
    ∃ a, ¬ fromInput recycle (.loc p,Heap.cell p .unit) a (some (.bool true,Heap.emp)) := by
  obtain ⟨q,e⟩ := InfiniteLoc.fresh [p]
  have ne : p ≠ q := Ne.symm (by simpa using e)
  refine ⟨prefer (fun _ => q),?_⟩
  rw [recycle_at]
  rintro ⟨r,h,b⟩
  have eq : r = q := (prefer_free rfl _).mp h
  subst r; simp [ne] at b

/-- When the input is in a missing class, it must have been issued
fresh. The client can therefore free and compare in that class only.
The argument is supplied explicitly. -/
theorem class_test (p : Loc) (w : Value Loc) :
    ∃ b : Var → Var → Expr Loc, ∀ q h, withParam b w (.loc q,h) =
      if (swap p q).act w = w then fromInput recycle (.loc q,h)
      else pure (.bool true,h) := by
  obtain ⟨e,t⟩ := recognize p w
  refine ⟨fun v x => ifThenElse (e (var v) (var x)) (invoke recycle (var x)) (bool true),?_⟩
  intro q h
  simp only [withParam,input,ifThenElse]
  rw [t q,Raw.if_bool]
  · split
    · next b =>
      rw [ite_eq_left (of_decide_eq_true b)]
      simp only [invoke,HeapLang.var,Raw.let_val]
      rfl
    · next b =>
      rw [ite_eq_right (fun d => b (decide_eq_true d))]
      rfl
  · rfl
  · rfl

/-- A test that recycles for a nonempty class containing no forwarded
location prevents every ordinary middle assertion, even an exact one. -/
theorem missed_class (new : A .unit)
    (kind : ∀ v, A v → v = .unit ∨ ∃ q, v = .loc q)
    (D : Loc → Prop) [DecidablePred D] (nonempty : ∃ p, D p)
    (miss : ∀ q, A (.loc q) → ¬ D q)
    (acts : ∀ q h, k (.loc q,h) = if D q then fromInput recycle (.loc q,h)
      else pure (.bool true,h)) :
    let P := Upper (Atom fun v h => A v ∧ emp h)
    let Q := Lower (Upper (Atom fun v (_ : Heap Loc) => v = Value.bool true))
    Triple P (fromInput issue ;; k) Q ∧ ¬ HasCut P (fromInput issue) k Q := by
  intro P Q
  have owned (p) (a : Allocator Loc) (m : a.offers Heap.emp p) :
      ¬ k (.loc p,Heap.cell p .unit) a none ∧
        ∃ h, k (.loc p,Heap.cell p .unit) a (some (.bool true,h)) := by
    rw [acts]; split
    · exact ⟨(recycle_hit p a m).1,_,(recycle_hit p a m).2⟩
    · exact ⟨(by intro e; cases e),_,rfl⟩
  have each (v : Value Loc) (ok : A v) (a : Allocator Loc) :
      ¬ (fromInput issue ;; k) (v,Heap.emp) a none ∧
      ∃ h, (fromInput issue ;; k) (v,Heap.emp) a (some (.bool true,h)) := by
    rcases kind _ ok with rfl|⟨q,rfl⟩
    · constructor
      · intro bad
        rcases seq_fault.mp bad with e|⟨x,m,v⟩
        · rw [issue_new] at e
          obtain ⟨_,_,e⟩ := e; contradiction
        · rw [issue_new] at m
          obtain ⟨p,w,e⟩ := m
          cases Option.some.inj e
          exact (owned p a w).1 v
      · obtain ⟨p,u⟩ := a.ready Heap.emp
        obtain ⟨h,m⟩ := (owned p a u).2
        exact ⟨h,seq_normal.mpr ⟨_,by rw [issue_new]; exact ⟨p,u,rfl⟩,m⟩⟩
    · have e : (fromInput issue ;; k) (.loc q,Heap.emp) = pure (.bool true,Heap.emp) := by
        rw [seq,extend,issue_old (by simp),pure_bind,acts,ite_eq_right (miss _ ok)]
      rw [e]
      exact ⟨(by intro d; cases d),_,rfl⟩
  constructor
  · rintro X ⟨r,g,b⟩
    obtain ⟨⟨v,h⟩,m⟩ := r.live
    obtain ⟨ok,emp⟩ := upper_atom.mp b m
    change h = Heap.emp at emp; subst h
    obtain ⟨a,p⟩ := origin g m
    obtain ⟨l,d⟩ := (each v ok a).2
    have hit : observe (extend (fromInput issue ;; k) X) (some (.bool true,l)) :=
      ⟨a,step.mpr ⟨_,p,d⟩⟩
    refine ⟨⟨_,_,hit⟩,⟨safe_extend g ?_,fun _ => Iff.rfl⟩,lower_upper_atom.mpr ⟨_,hit,rfl⟩⟩
    rintro a ⟨w,h⟩ u
    obtain ⟨allow,e⟩ := upper_atom.mp b (seen g u)
    change h = Heap.emp at e; subst h
    exact (each w allow a).1
  · rintro ⟨M,t,u⟩
    obtain ⟨p,m⟩ := nonempty
    obtain ⟨a,fail⟩ := recycle_miss p
    have one : M (Group.one (.loc p,Heap.cell p .unit)) := by
      apply reach_le t
      rw [issue_reach new]
      apply upper_atom.mpr; rintro _ rfl
      exact .inr ⟨p,rfl,rfl⟩
    obtain ⟨s,d,c⟩ := u.test a _ one
    obtain ⟨⟨w,h⟩,q,rfl⟩ := lower_upper_atom.mp c
    have l := (d.mem _).mpr q
    rw [acts,ite_eq_left m] at l
    obtain ⟨_,_,e⟩ := (recycle_at ..).mp l
    have eh : h = Heap.emp := congrArg Prod.snd (Option.some.inj e)
    subst h
    exact fail l

/-- With a fixed external argument, the allowed forwarded addresses
must meet each class left indistinguishable by that argument. This
condition suffices for a single middle assertion for all the clients,
and is necessary even if each goal gets to choose its own assertion. -/
theorem cuts_parameter (new : A .unit)
    (kind : ∀ v, A v → v = .unit ∨ ∃ q, v = .loc q) (w : Value Loc) :
    let P := Upper (Atom fun v h => A v ∧ emp h)
    (∀ b Q, Triple P (fromInput issue ;; withParam b w) Q →
      HasCut P (fromInput issue) (withParam b w) Q) ↔
    ∀ p, ∃ q, A (.loc q) ∧ (swap p q).act w = w := by
  intro P
  constructor
  · intro cuts p
    apply Classical.byContradiction; intro bad
    obtain ⟨b,acts⟩ := class_test p w
    have same : (swap p p).act w = w := by
      obtain ⟨_,h⟩ := Renaming.Supported.value w
      apply h
      intro r _
      by_cases e : r = p <;> simp [swap,e]
    obtain ⟨t,u⟩ := missed_class new kind (fun q => (swap p q).act w = w)
      ⟨p,same⟩ (fun q h e => bad ⟨q,h,e⟩) (k := withParam b w) acts
    exact u (cuts b _ t)
  · intro cover b Q t
    refine ⟨_,issue_contract A, (issue_iff (withParam_prog b w) new ?_).mp t⟩
    intro safe p a fault
    obtain ⟨q,m,e⟩ := cover p
    have z := (withParam_rename b w (swap p q) (.loc p,Heap.emp) a none).mp fault
    rw [e] at z
    exact safe q m ((swap p q).policy a) (by simpa [Renaming.onRow] using z)

/-- A public unary client has no external address. A single allowed
dangling token suffices, regardless of the number of fresh addresses.
For the converse the missing class is the entire address space. -/
theorem cuts_unary (new : A .unit)
    (kind : ∀ v, A v → v = .unit ∨ ∃ q, v = .loc q) :
    let P := Upper (Atom fun v h => A v ∧ emp h)
    (∀ b Q, Triple P (fromInput issue ;; fromInput b) Q →
      HasCut P (fromInput issue) (fromInput b) Q) ↔
    ∃ q, A (.loc q) := by
  intro P
  constructor
  · intro cuts
    apply Classical.byContradiction; intro bad
    obtain ⟨p,_⟩ := InfiniteLoc.fresh (Loc := Loc) []
    obtain ⟨t,u⟩ := missed_class new kind (fun _ => True)
      ⟨p,trivial⟩ (fun q h _ => bad ⟨q,h⟩) (k := fromInput recycle) (by intros; rfl)
    exact u (cuts recycle _ t)
  · rintro ⟨q,m⟩ b Q t
    refine ⟨_,issue_contract A,(issue_iff (fromInput_prog b) new ?_).mp t⟩
    intro safe p a fault
    have z := (fromInput_rename b (swap p q) (.loc p,Heap.emp) a none).mp fault
    exact safe q m ((swap p q).policy a) (by simpa [Renaming.onRow] using z)

/-- A finite basis for this family of clients. The list comprises the
location leaves of the parameter. Each of its distinct addresses needs
its own representative. A single additional name covers all other
addresses. No inspection of a location representation is involved. -/
theorem parameter_basis (w : Value Loc) :
    ∃ xs : List Loc, (∀ s : Renaming Loc, s.act w = w ↔ ∀ r ∈ xs, s.loc r = r) ∧
    ∀ A : Value Loc → Prop, A .unit → (∀ v, A v → v = .unit ∨ ∃ q, v = .loc q) →
    let P := Upper (Atom fun v h => A v ∧ emp h)
    (∀ b Q, Triple P (fromInput issue ;; withParam b w) Q →
      HasCut P (fromInput issue) (withParam b w) Q) ↔
    (∀ p ∈ xs, A (.loc p)) ∧ ∃ q, q ∉ xs ∧ A (.loc q) := by
  have names : ∃ xs : List Loc, ∀ s : Renaming Loc, s.act w = w ↔ ∀ r ∈ xs, s.loc r = r := by
    induction w with
    | loc p => exact ⟨[p],by simp⟩
    | pair u v l r =>
      obtain ⟨xs,h⟩ := l
      obtain ⟨ys,k⟩ := r
      refine ⟨xs ++ ys,?_⟩
      intro s
      simp only [Renaming.act,Value.pair.injEq,h,k,List.mem_append]
      exact ⟨fun a p e => e.elim (a.1 p) (a.2 p),
        fun a => ⟨fun p e => a p (.inl e),fun p e => a p (.inr e)⟩⟩
    | _ => exact ⟨[],by simp⟩
  obtain ⟨xs,h⟩ := names
  refine ⟨xs,h,?_⟩
  intro A new kind P
  refine (cuts_parameter new kind w).trans ?_
  constructor
  · intro cover
    constructor
    · intro p m
      obtain ⟨q,u,e⟩ := cover p
      have eq := (h _).mp e p m
      rw [swap_left] at eq
      exact eq ▸ u
    · obtain ⟨p,fresh⟩ := InfiniteLoc.fresh xs
      obtain ⟨q,u,e⟩ := cover p
      refine ⟨q,fun m => fresh ?_,u⟩
      have fixed := (h _).mp e q m
      have eq : p = q := by
        by_cases a : q = p
        · exact a.symm
        · simpa [swap,a] using fixed
      exact eq.symm ▸ m
  · rintro ⟨all,q,extra,u⟩ p
    by_cases m : p ∈ xs
    · refine ⟨p,all p m,(h _).mpr ?_⟩
      intro r _
      by_cases e : r = p <;> simp [swap,e]
    · refine ⟨q,u,(h _).mpr ?_⟩
      intro r z
      have rp : r ≠ p := fun e => m (e ▸ z)
      have rq : r ≠ q := fun e => extra (e ▸ z)
      simp [swap,rp,rq]

/-- Saturation can add a state without matching all of its individual
future observations to any one actual state. The entrance is the same
for all clients. The distinguishing continuation is a legal unary body. -/
theorem strict_saturation {K : Comp Loc → Prop} (gen : ∀ c, K c → Prog c)
    (idK : K (CSL.ret id)) (test : K (fromInput recycle)) :
    let S := fun Z => ∃ X, Sat (observe X) (Upper (Atom (Loc := Loc) fun _ => emp)) ∧
      extend (fromInput issue) X = Z
    ∃ Y, (∃ r, Sees Y r) ∧ saturate K S Y ∧ ¬ ∃ Z, S Z ∧ future K Z = future K Y := by
  intro S
  obtain ⟨p,_⟩ := InfiniteLoc.fresh (Loc := Loc) []
  obtain ⟨a,miss⟩ := recycle_miss p
  let y : Row Loc := (.loc p,.cell p .unit)
  let Y := fixed a (Group.one y)
  have vis : Sees Y (Group.one y) := fixed_sees a _
  refine ⟨Y,⟨_,vis⟩,?_,?_⟩
  · apply (middle_iff_saturate (f := fromInput issue)
      (P := Upper (Atom fun _ => emp))
      (M := Upper (Atom fun v h => (v ≠ .unit ∧ emp h) ∨ pt v .unit h))).mp
      (fun c u _ t => (issue_any (gen c u)).mp t) Y
    refine ⟨_,vis,upper_atom.mpr ?_⟩
    rintro _ rfl
    exact .inr ⟨p,rfl,rfl⟩
  · rintro ⟨_,⟨X,⟨r,h,pr⟩,rfl⟩,eq⟩
    have cell : Sat (observe (extend (fromInput issue) X)) (AtRow y) := by
      rw [← future_here idK,eq,future_here idK]
      exact ⟨_,vis,fun _ => Iff.rfl⟩
    obtain ⟨s,e,one⟩ := cell
    have must (x : Row Loc) (m : r.has x) : x = (.unit,Heap.emp) := by
      obtain ⟨v,g⟩ := x
      have empty : g = Heap.emp := upper_atom.mp pr m
      subst g
      by_cases b : v = .unit
      · exact Prod.ext b rfl
      obtain ⟨u,d⟩ := origin h m
      have old : s.has (v,Heap.emp) := (exit_iff e _).mpr ⟨u,_,d,by rw [issue_old b]; rfl⟩
      have owned : (v,Heap.emp) = y := (one _).mp old
      have bad := congrArg (fun t : Row Loc => t.2.get p) owned
      simp [y] at bad
    obtain ⟨x,m⟩ := r.live
    have pre : Sat (observe X) (UnitAtom emp) := by
      rw [unit_emp]
      refine ⟨r,h,?_⟩
      intro z
      change r.has z ↔ z = (.unit,Heap.emp)
      exact ⟨must z,fun u => (u.trans (must x m).symm).symm ▸ m⟩
    have post := new_reaches_true recycle_hit X pre
    rw [extend_seq] at post
    obtain ⟨t,b,l⟩ := (future_observe eq test _).mp post
    obtain ⟨_,rfl,g⟩ := (fixed_exit b _).mp (lower_atRow.mp l)
    exact miss g

theorem public_strict_saturation :
    let K := fun c : Comp Loc => ∃ k, c = fromInput k
    let S := fun Z => ∃ X, Sat (observe X) (Upper (Atom (Loc := Loc) fun _ => emp)) ∧
      extend (fromInput issue) X = Z
    ∃ Y, (∃ r, Sees Y r) ∧ saturate K S Y ∧ ¬ ∃ Z, S Z ∧ future K Z = future K Y := by
  intro K S
  exact strict_saturation (K := K) (by rintro _ ⟨k,rfl⟩; exact fromInput_prog k)
    ⟨var,rfl⟩ ⟨recycle,rfl⟩

end
end CSL.Handle
