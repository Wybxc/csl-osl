import CSL.Scope

/-! One input value can carry both dependencies of a lexical let.
The proof constructs a new body from public expression constructors.
It does not expect a host callback to ignore its symbolic arguments. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- Re-express a generated family with supplied symbolic variables.
The hypothesis on the assignment says that changing any future slot
leaves the supplied variables intact. It permits sharing a variable
and requires no inspection of the levels of symbolic variables. -/
theorem rebind_generated {e : (Nat → Value Loc) → Raw.Expr Loc} (gen : Generated e) :
    ∃ build : (Nat → Var) → Expr Loc, ∀ σ n ρ τ,
      (∀ ρ' : Nat → Value Loc, (∀ j < n, ρ' j = ρ j) → ∀ i,
        (var (σ i) : Expr Loc).eval n ρ' = Raw.val (τ i)) →
      (build σ).eval n ρ = e τ := by
  induction gen with
  | var i => exact ⟨fun σ => var (σ i),fun _ _ ρ _ ok => ok ρ (fun _ _ => rfl) i⟩
  | unit => exact ⟨fun _ => unit,fun _ _ _ _ _ => rfl⟩
  | int i => exact ⟨fun _ => int i,fun _ _ _ _ _ => rfl⟩
  | bool b => exact ⟨fun _ => bool b,fun _ _ _ _ _ => rfl⟩
  | diverge => exact ⟨fun _ => diverge,fun _ _ _ _ _ => rfl⟩
  | fault => exact ⟨fun _ => fault,fun _ _ _ _ _ => rfl⟩
  | letIn i _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    refine ⟨fun σ => letIn (u σ) (fun x => v (fun j => if j = i then x else σ j)),?_⟩
    intro σ n ρ τ ok
    simp only [letIn,bindAt,h σ n ρ τ ok]
    apply congrArg (Raw.letIn _)
    funext w
    apply g
    intro ρ' agree j
    by_cases a : j = i
    · simp only [a,ite_true,var,agree n (Nat.lt_succ_self n)]
    · simp only [a,ite_false]
      apply ok
      intro m small
      rw [agree m (Nat.lt_succ_of_lt small),ite_eq_right (Nat.ne_of_lt small)]
  | invoke _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    refine ⟨fun σ => invoke (fun x => v (fun _ => x)) (u σ),?_⟩
    intro σ n ρ τ ok
    simp only [invoke,h σ n ρ τ ok]
    apply congrArg (Raw.letIn _)
    funext w
    apply g
    intro ρ' agree j
    simp only [var,agree 0 (by decide)]
  | choices _ ih =>
    obtain ⟨t,h⟩ := Classical.axiomOfChoice ih
    refine ⟨fun σ => choices fun j => t j σ,?_⟩
    intro σ n ρ τ ok
    apply congrArg Raw.choices
    funext j; exact h j σ n ρ τ ok
  | project b _ ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨fun σ => project b (u σ), fun σ n ρ τ ok => by simp only [project,h σ n ρ τ ok]⟩
  | «ref» _ ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨fun σ => «ref» (u σ), fun σ n ρ τ ok => by simp only [«ref»,h σ n ρ τ ok]⟩
  | load _ ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨fun σ => load (u σ), fun σ n ρ τ ok => by simp only [load,h σ n ρ τ ok]⟩
  | release _ ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨fun σ => release (u σ), fun σ n ρ τ ok => by simp only [release,h σ n ρ τ ok]⟩
  | thenDo _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => thenDo (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [thenDo,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | pair _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => pair (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [pair,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | store _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => store (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [store,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | equal _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => equal (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [equal,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | arith op _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => arith op (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [arith,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | cmp op _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => cmp op (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [cmp,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | loop _ _ ie ik =>
    obtain ⟨u,h⟩ := ie
    obtain ⟨v,g⟩ := ik
    exact ⟨fun σ => whileDo (u σ) (v σ), fun σ n ρ τ ok => by
      simp only [whileDo,h σ n ρ τ ok,g σ n ρ τ ok]⟩
  | ite _ _ _ it ie ik =>
    obtain ⟨u,h⟩ := it
    obtain ⟨v,g⟩ := ie
    obtain ⟨w,f⟩ := ik
    exact ⟨fun σ => ifThenElse (u σ) (v σ) (w σ), fun σ n ρ τ ok => by
      simp only [ifThenElse,h σ n ρ τ ok,g σ n ρ τ ok,f σ n ρ τ ok]⟩

/-- Rebuild the lexical body once. Both a fixed external argument
and a pair supplied at run time can now use the same body. -/
private theorem pair_body (t : Expr Loc) :
    ∃ b : Var → Var → Expr Loc,
      let d := fun z => [heap| let: u := Fst z in let: v := Snd z in {b u v}]
      ∀ (x y : Value Loc) h,
        fromInput d (.pair x y,h) =
          (t.eval 2 (fun j => if j = 1 then y else x)).run (y,h) ∧
        fromInput d (.pair x y,h) = withParam b x (y,h) := by
  obtain ⟨build,hb⟩ := rebind_generated (t.generated 2)
  let b := fun u v => build (fun j => if j = 1 then v else u)
  refine ⟨b,?_⟩
  intro d x y h
  have run : fromInput d (.pair x y,h) =
      (t.eval 2 (fun j => if j = 1 then y else x)).run (y,h) := by
    simp only [d,b,fromInput,input,letIn,bindAt,project,var,Raw.project_pair,
      Raw.let_val,ite_true,Bool.false_eq_true,ite_false,Nat.zero_ne_one]
    apply Eq.trans _ (Raw.Expr.closed _ (.pair x y) y h)
    apply congrArg (fun q : Raw.Expr Loc => q.run (.pair x y,h))
    apply hb
    intro ρ' agree i
    by_cases a : i = 1
    · simp only [a,ite_true,var,agree 2 (by decide)]
    · simp only [a,ite_false,var,agree 1 (by decide),show (1:Nat) ≠ 2 by decide,ite_true]
  refine ⟨run,run.trans ?_⟩
  symm
  simp only [withParam,input,b]
  apply congrArg (fun q : Raw.Expr Loc => q.run (y,h))
  apply hb
  intro ρ' agree i
  by_cases a : i = 1
  · simp only [a,ite_true,var,agree 1 (by decide),Nat.one_ne_zero,ite_false]
  · simp only [a,ite_false,var,agree 0 (by decide),ite_true]

/-- One separately scoped continuation for *all* first expressions.
The selected body is an implementation under the new binders. There
is no assumption that just moving a host callback to another depth
would preserve its meaning. -/
theorem let_pair (k : Var → Var → Expr Loc) :
    ∃ b : Var → Var → Expr Loc,
      let d := fun z => [heap| let: u := Fst z in let: v := Snd z in {b u v}]
      (∀ e : Var → Expr Loc, fromInput (fun x => letIn (e x) (k x)) =
        fromInput (fun x => pair (var x) (e x)) ;; fromInput d) ∧
      (∀ x y h, fromInput d (.pair x y,h) = withParam b x (y,h)) := by
  simp only [fromInput_pair]
  simp only [fromInput,letIn,bindAt]
  generalize k _ _ = t
  obtain ⟨b,act⟩ := pair_body t
  refine ⟨b,?_,fun x y h => (act x y h).2⟩
  intro e
  funext ⟨x,h⟩
  simp only [input,Raw.let_run]
  generalize e _ = arg
  change _ = (((arg.eval 1 (fun _ => x)).run ;; ret (Value.pair x)) ;; _) (x,h)
  rw [seq_assoc]
  apply congrFun _ (x,h)
  apply congrArg (seq _)
  funext ⟨y,g⟩
  change _ = (pure (Value.pair x y,g) >>= fromInput (fun z =>
    [heap| let: u := Fst z in let: v := Snd z in {b u v}]))
  rw [pure_bind]
  exact (act x y g).1.symm

/-- A malformed input to this pair pattern faults before the body. -/
theorem unpack_nonpair (b : Var → Var → Expr Loc) {v : Value Loc}
    (bad : ¬ ∃ x y, v = .pair x y) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (fun w => [heap| let: x := Fst w in let: y := Snd w in {b x y}])
      (v,h) a z ↔ z = none := by
  have e : Raw.project true (Raw.val v) = Raw.fault := by
    unfold Raw.project
    rw [Raw.let_val]
    cases v <;> first | rfl | exact False.elim (bad ⟨_,_,rfl⟩)
  simp only [fromInput,input,letIn,bindAt,project,var,Raw.let_run,e,seq,extend_apply,
    Outcome.bind_mem]
  change (z = none ∧ none = (none : Option (Row Loc))) ∨ (∃ x, some x = none ∧ _) ↔ _
  simp

theorem return_pair (e : Var → Expr Loc) :
    fromInput (fun x => [heap| let: y := {e x} in (x,y)]) =
      fromInput (fun x => [heap| (x,{e x})]) := by
  rw [fromInput_pair]
  funext z
  simp only [fromInput,input,letIn,bindAt,var,pair,Raw.binary_val,Raw.let_run,
    ite_true,Nat.zero_ne_one,ite_false]
  rfl

/-- Fix the input assertion. Replacement for all ordinary contracts of
the paired producer is equivalent to preservation of clients justified
by a public cut on the pair. The factorization must work uniformly for
every producer. No assumption of a cut for every valid client is made. -/
theorem lexical_replacement (P : Ctx Loc) (f g : Var → Expr Loc) :
    (∀ M : Ctx Loc, Triple P (fromInput fun x => pair (var x) (f x)) M →
      Triple P (fromInput fun x => pair (var x) (g x)) M) ↔
    ∀ (k : Var → Var → Expr Loc) (d : Var → Expr Loc) (Q : Ctx Loc),
      (∀ e : Var → Expr Loc, fromInput (fun x => letIn (e x) (k x)) =
        fromInput (fun x => pair (var x) (e x)) ;; fromInput d) →
      HasCut P (fromInput fun x => pair (var x) (f x)) (fromInput d) Q →
      Triple P (fromInput fun x => letIn (g x) (k x)) Q := by
  constructor
  · rintro incl k d Q uniform ⟨M,t,u⟩
    rw [uniform]
    exact (incl M t).bind u
  · intro all M t
    rw [← return_pair]
    refine all (fun x y => pair (var x) (var y)) var M ?_ ⟨M,t,?_⟩
    · intro e
      rw [return_pair,fromInput_var]
      funext z
      change _ = (_ >>= pure)
      rw [bind_pure]
    · rw [fromInput_var]; exact Triple.identity _

/-- Sequencing that discards the first result needs only the input
again. In particular it does not need a dummy unit field in a pair. -/
theorem keep_input (e k : Var → Expr Loc) :
    fromInput (fun x => [heap| {e x} ;; {k x}]) =
      fromInput (fun x => [heap| {e x} ;; x]) ;; fromInput k := by
  funext ⟨x,h⟩
  simp only [fromInput,input,thenDo,var,Raw.seq_run]
  generalize e _ = arg
  generalize k _ = cont
  change _ = (((arg.eval 1 (fun _ => x)).run ;; constVal x) ;; _) (x,h)
  rw [seq_assoc]
  apply congrFun _ (x,h)
  apply congrArg (seq _)
  funext ⟨y,g⟩
  change _ = (pure (x,g) >>= (fun z => (cont.eval 1 (fun _ => z.1)).run z))
  rw [pure_bind]
  exact Raw.Expr.closed _ _ _ _

/-- At a unary call the internal construction witness and the public
expression constructors describe exactly the same denotations. -/
theorem generated_unary_iff (c : Comp Loc) :
    (∃ lib : Var → Expr Loc, c = fromInput lib) ↔
      ∃ e, Generated e ∧ c = input fun v => (e (fun _ => v)).run := by
  constructor
  · rintro ⟨lib,rfl⟩
    unfold fromInput
    generalize lib _ = body
    exact ⟨body.eval 1,body.generated 1,rfl⟩
  · rintro ⟨e,g,rfl⟩
    obtain ⟨build,hb⟩ := rebind_generated g
    refine ⟨fun x => build (fun _ => x),?_⟩
    funext z
    simp only [input,fromInput]
    symm
    apply congrArg (fun t : Raw.Expr Loc => t.run z)
    apply hb
    intro ρ' agree _
    simp only [var,agree 0 (by decide)]

end
end CSL.HeapLang
