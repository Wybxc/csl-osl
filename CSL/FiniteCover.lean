import CSL.PolicyLimit

/-! Every result of a public expression in the limiting policy is
already forced by a finite stage of its table. The stage can depend on
the derivation. In a choice we keep the witnessing branch, even when
there are infinitely many other branches. -/
namespace CSL.HeapLang
noncomputable section
open FiniteCover Renaming
variable {Loc I : Type} [InfiniteLoc Loc]

namespace FiniteCover.Limit

/-- Both normal and fault witnesses persist. The extra fact for normal
rows ensures that a subsequent computation can use the same table. -/
def Tracks (d : Limit Loc) (c : Comp Loc) : Prop :=
  ∀ x, d.value x.1 → d.heap x.2 → ∀ z, c x d.policy z →
    (∀ y, z = some y → d.value y.1 ∧ d.heap y.2) ∧
      ∃ n, ∀ a, d.stage n a → c x a z

namespace Tracks
variable {d : Limit Loc} {c k : Comp Loc}

theorem ret (e : Value Loc → Value Loc) (f : ∀ u, d.value u → d.value (e u)) :
    d.Tracks (CSL.ret e) := by
  intro x v h z t
  refine ⟨?_,0,fun _ _ => t⟩
  intro y eq
  cases Option.some.inj (eq.symm.trans t)
  exact ⟨f x.1 v,h⟩

theorem val {v} (u : d.value v) : d.Tracks (constVal v) :=
  ret _ (fun _ _ => u)

theorem fault (d : Limit Loc) : d.Tracks Raw.fault.run := by
  intro x v h z t
  change z = none at t
  subst z
  exact ⟨by simp,0,fun _ _ => rfl⟩

theorem seq (g : d.Tracks c) (f : d.Tracks k) : d.Tracks (c ;; k) := by
  intro x u v z t
  rcases (Outcome.bind_mem (c x d.policy) (fun y => k y d.policy) z).mp t with
    ⟨rfl,bad⟩|⟨y,p,q⟩
  · obtain ⟨_,n,s⟩ := g x u v none bad
    exact ⟨by simp,n,fun a l => seq_fault.mpr (.inl (s a l))⟩
  obtain ⟨on',i,r⟩ := g x u v _ p
  obtain ⟨m,h⟩ := on' y rfl
  obtain ⟨post,j,w⟩ := f y m h _ q
  refine ⟨post,i+j,fun a l => ?_⟩
  exact (Outcome.bind_mem (c x a) (fun y => k y a) z).mpr
    (.inr ⟨y,r a (d.earlier (Nat.le_add_right i j) _ l),
      w a (d.earlier (Nat.le_add_left j i) _ l)⟩)

theorem input {k : Value Loc → Comp Loc} (h : ∀ v, d.value v → d.Tracks (k v)) :
    d.Tracks (CSL.input k) := fun x u => h x.1 u x u

theorem choice {cs : I → Comp Loc} (h : ∀ i, d.Tracks (cs i)) :
    d.Tracks (CSL.choice cs) := by
  rintro x u v z ⟨i,t⟩
  obtain ⟨p,n,g⟩ := h i x u v _ t
  exact ⟨p,n,fun a l => ⟨i,g a l⟩⟩

theorem alloc (w) (uw : d.value w) : d.Tracks (CSL.alloc w) := by
  rintro x _ h _ ⟨p,u,rfl⟩
  obtain ⟨q,n,v⟩ := d.offer _ _ h u
  refine ⟨?_,n,fun a k => ⟨p,v a k,rfl⟩⟩
  intro y e
  cases Option.some.inj e
  exact ⟨q,d.put _ _ _ h q (by rintro z t; cases Option.some.inj t; exact uw)⟩

theorem access (p) (hp : d.value p) {op : Value Loc → Value Loc × Option (Value Loc)}
    (leg : ∀ v, d.value v → d.value (op v).1 ∧ (∀ w, (op v).2 = some w → d.value w)) :
    d.Tracks (CSL.access p op) := by
  rintro ⟨w,h⟩ _ u z t
  refine ⟨?_,0,fun _ _ => t⟩
  rintro y rfl
  by_cases isLoc : ∃ q, p = .loc q
  · obtain ⟨q,rfl⟩ := isLoc
    cases e : h.get q with
    | none => rw [access_missing e] at t; contradiction
    | some v =>
      rw [access_hit e] at t
      cases Option.some.inj t
      obtain ⟨out,valid⟩ := leg _ (d.get _ _ _ u hp e)
      exact ⟨out,d.put h q _ u hp valid⟩
  · rw [access_invalid isLoc] at t; contradiction

theorem branch (b : Value Loc → Bool) (t : d.Tracks c) (u : d.Tracks k) :
    d.Tracks (CSL.branch b c k) := by
  apply input; intro v _; split
  · exact t
  · exact u

theorem onFalse (u : d.Tracks c) : d.Tracks (Raw.onFalse c) := by
  apply input
  intro v _; cases v with
  | bool b => cases b; exact u; exact fault _
  | _ => exact fault _

theorem approx (b : Value Loc → Bool) (t : d.Tracks c) (n : Nat) :
    d.Tracks (CSL.approx b c n) := by
  induction n with
  | zero => exact fun _ _ _ _ u => False.elim u
  | succ n ih => exact branch b (t.seq ih) (ret id fun _ h => h)

theorem loop (b : Value Loc → Bool) (t : d.Tracks c) : d.Tracks (CSL.loop b c) :=
  choice (approx b t)

theorem letIn {e : Raw.Expr Loc} {b : Value Loc → Raw.Expr Loc} (u : d.Tracks e.run)
    (v : ∀ w, d.value w → d.Tracks (b w).run) : d.Tracks (Raw.letIn e b).run :=
  u.seq (input v)

theorem intOp {e f : Raw.Expr Loc} (op : Int → Int → Value Loc)
    (h : ∀ i j, d.value (op i j)) (u : d.Tracks e.run) (v : d.Tracks f.run) :
    d.Tracks (Raw.intOp op e f).run := by
  unfold Raw.intOp
  apply letIn v; intro y _
  apply letIn u; intro x _
  cases x <;> cases y <;> first | exact fault _ | exact val (h _ _)

end Tracks
end FiniteCover.Limit


open FiniteCover.Limit

theorem Generated.tracks {e : (Nat → Value Loc) → Raw.Expr Loc} (t : Generated e)
    (d : Limit Loc) (ρ : Nat → Value Loc) (known : ∀ j, d.value (ρ j)) :
    d.Tracks (e ρ).run := by
  induction t generalizing ρ with
  | var i => exact Tracks.val (known i)
  | unit => exact Tracks.val d.unit
  | int i => exact Tracks.val (d.int _)
  | bool b => exact Tracks.val (d.bool _)
  | diverge => exact fun _ _ _ _ u => False.elim u
  | fault => exact Tracks.fault d
  | letIn i _ _ ie ik =>
    unfold bindAt
    apply Tracks.letIn (ie ρ known)
    intro w ew
    refine ik _ fun j => ?_
    split
    · exact ew
    · exact known _
  | invoke _ _ ie ib =>
    apply Tracks.letIn (ie ρ known)
    intro w ew; exact ib (fun _ => w) (fun _ => ew)
  | thenDo _ _ ie ik => exact (ie ρ known).seq (ik ρ known)
  | choices _ ih => exact Tracks.choice (fun i => ih i ρ known)
  | pair _ _ il ir =>
    unfold Raw.binary
    apply Tracks.letIn (ir ρ known); intro v hv
    apply Tracks.letIn (il ρ known); intro u hu
    exact Tracks.val (d.pair _ _ hu hv)
  | project b _ ih =>
    unfold Raw.project
    apply Tracks.letIn (ih ρ known)
    intro w hw
    cases w with
    | pair x y =>
      obtain ⟨u,v⟩ := d.split _ _ hw
      cases b; exact Tracks.val v; exact Tracks.val u
    | _ => exact Tracks.fault d
  | «ref» _ ih => exact (ih ρ known).seq (.input Tracks.alloc)
  | load _ ih =>
    apply Tracks.seq (ih ρ known)
    apply Tracks.input; intro p hp
    apply Tracks.access p hp
    intro v hv
    exact ⟨hv,by rintro _ e; cases Option.some.inj e; exact hv⟩
  | release _ ih =>
    apply Tracks.seq (ih ρ known)
    apply Tracks.input; intro p hp
    apply Tracks.access p hp
    exact fun _ _ => ⟨d.unit,fun _ e => nomatch e⟩
  | store _ _ ip ie =>
    unfold Raw.store
    apply Tracks.letIn (ie ρ known); intro w hw
    apply Tracks.seq (ip ρ known)
    apply Tracks.input; intro p hp
    apply Tracks.access p hp
    exact fun _ _ => ⟨d.unit,by rintro _ e; cases Option.some.inj e; exact hw⟩
  | equal _ _ il ir =>
    unfold Raw.equal Raw.binary
    apply Tracks.letIn (ir ρ known); intro _ _
    apply Tracks.letIn (il ρ known); intro _ _
    exact Tracks.val (d.bool _)
  | arith op _ _ il ir =>
    exact Tracks.intOp _ (fun _ _ => d.int _) (il ρ known) (ir ρ known)
  | cmp op _ _ il ir =>
    exact Tracks.intOp _ (fun _ _ => d.bool _) (il ρ known) (ir ρ known)
  | ite _ _ _ it ie ik =>
    exact (it ρ known).seq (Tracks.branch _ (ie ρ known) (ik ρ known).onFalse)
  | loop _ _ it ie =>
    exact (it ρ known).seq ((Tracks.loop _ ((ie ρ known).seq (it ρ known))).seq
      (Tracks.val d.unit).onFalse)

theorem Expr.tracks (e : Expr Loc) (d : Limit Loc) : d.Tracks e.run :=
  (e.generated 0).tracks d _ (fun _ => d.unit)

theorem fromInput_tracks (k : Var → Expr Loc) (d : Limit Loc) : d.Tracks (fromInput k) := by
  apply Tracks.input
  intro w u
  exact (Expr.generated _ _).tracks d _ (fun _ => u)

theorem withParam_tracks (k : Var → Var → Expr Loc) (d : Limit Loc)
    {p : Value Loc} (h : d.value p) : d.Tracks (withParam k p) := by
  apply Tracks.input
  intro w u
  apply Generated.tracks (Expr.generated _ _)
  intro i
  split
  · exact h
  · exact u


/-- The fixed input and every question together need only finitely many
distinguished names. If every policy admits a witnessing index, a finite
list of indices suffices for all policies. Both result kinds are allowed. -/
theorem finite_cover (x : Row Loc) (vs : List (Value Loc)) (c : I → Comp Loc)
    (event : I → Option (Row Loc) → Prop)
    (code : Supported (fun s => ∀ i, s.Related (c i) (c i)))
    (test : Supported (fun s => ∀ i z, event i (z.map s.onRow) → event i z))
    (run : ∀ d : Limit Loc, (∀ v ∈ vs, d.value v) → ∀ i, d.Tracks (c i))
    (hit : ∀ a, ∃ i z, c i x a z ∧ event i z) :
    ∃ js : List I, ∀ a, ∃ i ∈ js, ∃ z, c i x a z ∧ event i z := by
  let win (i : I) (a : Allocator Loc) := ∃ z, c i x a z ∧ event i z
  have symm : Supported (fun s => ∀ i a, win i (s.policy a) → win i a) := by
    apply (Supported.inputRow x).bind (code.and test)
    rintro s fixed ⟨transport,respect⟩ i a ⟨z,u,h⟩
    have eq : (z.map s.onRow).map s.onRow = z := by cases z <;> simp
    refine ⟨z.map s.onRow,(transport i x a _).mpr ?_,respect i _ ?_⟩
    · rw [fixed,eq]; exact u
    · rw [eq]; exact h
  apply Classical.byContradiction; intro no
  have bad (js : List I) : ∃ a, ∀ i ∈ js, ¬ win i a := by
    apply Classical.byContradiction; intro d
    refine no ⟨js,fun a => ?_⟩
    apply Classical.byContradiction; intro fail
    exact d ⟨a,fun i m u => fail ⟨i,m,u⟩⟩
  obtain ⟨d,u,g,h⟩ := limit_of_misses symm bad (x.1 :: vs) [x.2]
  obtain ⟨i,z,m,f⟩ := hit d.policy
  have follows := run d (fun v w => u v (List.mem_cons_of_mem _ w)) i
  obtain ⟨_,n,b⟩ := follows x (u _ (by simp)) (g _ (by simp)) z m
  obtain ⟨a,p,q⟩ := h n [i]
  exact q i (by simp) ⟨z,b _ p,f⟩

/-- Public programs need no extra condition on their code. The same
finite support must work for all the output tests together. -/
theorem finite_answers (x : Row Loc) (ks : I → Var → Expr Loc)
    (q : I → Value Loc → HProp Loc)
    (support : Supported (fun s => ∀ i y, row (q i) (s.onRow y) → row (q i) y))
    (hit : ∀ a, ∃ i y, fromInput (ks i) x a (some y) ∧ row (q i) y) :
    ∃ js : List I, ∀ a, ∃ i ∈ js, ∃ y, fromInput (ks i) x a (some y) ∧ row (q i) y := by
  let event := fun i (z : Option (Row Loc)) => ∃ y, z = some y ∧ row (q i) y
  have test : Supported (fun s => ∀ i z, event i (z.map s.onRow) → event i z) := by
    obtain ⟨xs,f⟩ := support
    refine ⟨xs,?_⟩
    rintro s u i (_|y) ⟨w,e,m⟩
    · contradiction
    · cases Option.some.inj e
      exact ⟨_,rfl,f s u i y m⟩
  have intro' (a : Allocator Loc) : ∃ i z, fromInput (ks i) x a z ∧ event i z := by
    obtain ⟨i,y,m,t⟩ := hit a
    exact ⟨i,_,m,y,rfl,t⟩
  obtain ⟨js,u⟩ := finite_cover x [] (fun i => fromInput (ks i)) event
    ⟨[],fun s _ i => fromInput_rename _ s⟩ test (fun d _ i => fromInput_tracks _ d) intro'
  refine ⟨js,fun a => ?_⟩
  obtain ⟨i,m,_,b,y,rfl,t⟩ := u a
  exact ⟨i,m,y,b,t⟩

theorem finite_progress (x : Row Loc) (ks : I → Var → Expr Loc)
    (hit : ∀ a, ∃ i y, fromInput (ks i) x a (some y)) :
    ∃ js : List I, ∀ a, ∃ i ∈ js, ∃ y, fromInput (ks i) x a (some y) := by
  have h (a : Allocator Loc) : ∃ i y, fromInput (ks i) x a (some y) ∧ True := by
    obtain ⟨i,y,t⟩ := hit a
    exact ⟨i,y,t,trivial⟩
  obtain ⟨js,g⟩ := finite_answers x ks (fun _ _ _ => True)
    ⟨[],fun _ _ _ _ _ => trivial⟩ h
  refine ⟨js,fun a => ?_⟩
  obtain ⟨i,m,y,t,_⟩ := g a
  exact ⟨i,m,y,t⟩

end
end CSL.HeapLang
