import CSL.Enumeration
import CSL.Lexical

/-! A countable family of public experiments generates every public unary
denotation by taking unions. There may be many more denotations than
experiments. The argument works uniformly in the environment, the
current row, the allocator and the outcome, including faults. -/
namespace CSL.HeapLang
noncomputable section
open Classical
variable {Loc I J : Type} [InfiniteLoc Loc]

private abbrev Family (Loc : Type) [InfiniteLoc Loc] := (Nat → Value Loc) → Raw.Expr Loc

/-- A union of a nonempty selection of members of B. -/
private def Span (B : Family Loc → Prop) (e : Family Loc) :=
  ∃ (I : Type) (_ : Nonempty I) (u : I → Family Loc),
    (∀ i, B (u i)) ∧ ∀ ρ, (e ρ).run = choice (fun i => (u i ρ).run)

variable {B : Family Loc → Prop} {e l r t : Family Loc}

private theorem Span.one (h : B e) : Span B e := by
  refine ⟨Unit,inferInstance,fun _ => e,fun _ => h,?_⟩
  intro ρ; funext x a z
  exact propext ⟨fun m => ⟨(),m⟩,by rintro ⟨_,m⟩; exact m⟩

private theorem Span.merge [Nonempty I] (u : I → Family Loc)
    (all : ∀ i, Span B (u i))
    (eq : ∀ ρ, (e ρ).run = choice (fun i => (u i ρ).run)) : Span B e := by
  obtain ⟨J,p⟩ := Classical.axiomOfChoice all
  have ne (i) : Nonempty (J i) := (p i).choose
  obtain ⟨s,g⟩ := Classical.axiomOfChoice (fun i => (p i).choose_spec)
  have hs (i) := (g i).1
  have ex (i) := (g i).2
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ne i
  refine ⟨Σ i, J i,⟨i,j⟩,fun t => s t.1 t.2,fun t => hs t.1 t.2,?_⟩
  intro ρ; rw [eq]
  funext x a z; apply propext
  simp only [choice,ex]
  exact ⟨by rintro ⟨j,k,m⟩; exact ⟨⟨j,k⟩,m⟩,by rintro ⟨⟨j,k⟩,m⟩; exact ⟨j,k,m⟩⟩

private theorem seq_both [Nonempty J] (ks : I → Comp Loc) (fs : J → Comp Loc) :
    (choice ks ;; choice fs) = choice (fun i : I × J => ks i.1 ;; fs i.2) := by
  rw [Raw.choice_seq]
  funext x a z; apply propext
  simp only [choice,Raw.seq_choice,Prod.exists]

/-- Includes let, invocation in a new scope, and sequencing. -/
private theorem Span.bind (left : Span B l) (right : Span B r)
    (env : (Nat → Value Loc) → Value Loc → Nat → Value Loc)
    (build : ∀ u v, B u → B v →
      B (fun ρ => Raw.letIn (u ρ) fun w => v (env ρ w))) :
    Span B (fun ρ => Raw.letIn (l ρ) fun w => r (env ρ w)) := by
  obtain ⟨I,hi,u,t,ex⟩ := left
  obtain ⟨J,hj,v,b,ey⟩ := right
  letI : Nonempty I := hi
  letI : Nonempty J := hj
  refine ⟨I × J,inferInstance,fun ij ρ => Raw.letIn (u ij.1 ρ)
    fun w => v ij.2 (env ρ w),fun ij => build _ _ (t ij.1) (b ij.2),?_⟩
  intro ρ
  have d : (input fun w => (r (env ρ w)).run) =
      choice (fun j => input fun w => (v j (env ρ w)).run) := by
    funext x; simp only [input,ey]; rfl
  rw [Raw.let_run,ex,d,seq_both]; rfl

private theorem Span.unary (h : Span B e)
    (op : Raw.Expr Loc → Raw.Expr Loc) (k : Comp Loc)
    (law : ∀ a, (op a).run = a.run ;; k)
    (build : ∀ u, B u → B (fun ρ => op (u ρ))) : Span B (fun ρ => op (e ρ)) := by
  obtain ⟨I,hi,u,t,ex⟩ := h
  refine ⟨I,hi,fun i ρ => op (u i ρ),fun i => build _ (t i),?_⟩
  intro ρ; simp only [law,ex,Raw.choice_seq]

/-- Both operands are evaluated, right first, before inspecting their values. -/
private theorem Span.binary (left : Span B l) (right : Span B r)
    (op : Raw.Expr Loc → Raw.Expr Loc → Raw.Expr Loc) (k : Value Loc → Comp Loc)
    (law : ∀ a b, (op a b).run = b.run ;; input fun w => a.run ;; k w)
    (build : ∀ u v, B u → B v → B (fun ρ => op (u ρ) (v ρ))) :
    Span B (fun ρ => op (l ρ) (r ρ)) := by
  obtain ⟨I,hi,u,t,ex⟩ := left
  obtain ⟨J,hj,v,b,ey⟩ := right
  letI : Nonempty I := hi
  letI : Nonempty J := hj
  refine ⟨J × I,inferInstance,fun ij ρ => op (u ij.2 ρ) (v ij.1 ρ),
    fun ij => build _ _ (t ij.2) (b ij.1),?_⟩
  intro ρ
  have d : (input fun w => (l ρ).run ;; k w) =
      choice (fun i => input fun w => (u i ρ).run ;; k w) := by
    funext x; simp only [input,ex,Raw.choice_seq]; rfl
  rw [law,ey,d,seq_both]
  simp only [law]

private theorem Span.branch (test : Span B t) (yes : Span B l) (no : Span B r)
    (build : ∀ e u v, B e → B u → B v →
      B (fun ρ => Raw.ifThenElse (e ρ) (u ρ) (v ρ))) :
    Span B (fun ρ => Raw.ifThenElse (t ρ) (l ρ) (r ρ)) := by
  obtain ⟨I,hi,u,a,ex⟩ := yes
  obtain ⟨J,hj,v,b,ey⟩ := no
  obtain ⟨L,hl,w,d,ez⟩ := test
  letI : Nonempty I := hi
  letI : Nonempty J := hj
  letI : Nonempty L := hl
  refine ⟨L × I × J,inferInstance,fun i ρ =>
    Raw.ifThenElse (w i.1 ρ) (u i.2.1 ρ) (v i.2.2 ρ),
    fun i => build _ _ _ (d _) (a _) (b _),?_⟩
  intro ρ
  have split : CSL.branch Raw.isTrue (l ρ).run (Raw.onFalse (r ρ).run) =
      choice (fun i : I × J =>
        CSL.branch Raw.isTrue (u i.1 ρ).run (Raw.onFalse (v i.2 ρ).run)) := by
    funext ⟨x,h⟩ α z; apply propext
    rw [ex,ey]
    cases x with
    | bool f =>
      cases f
      · exact ⟨by rintro ⟨j,m⟩; exact ⟨(Classical.choice hi,j),m⟩,
          by rintro ⟨i,m⟩; exact ⟨i.2,m⟩⟩
      · exact ⟨by rintro ⟨i,m⟩; exact ⟨(i,Classical.choice hj),m⟩,
          by rintro ⟨i,m⟩; exact ⟨i.1,m⟩⟩
    | _ => exact ⟨fun m => ⟨(Classical.choice hi,Classical.choice hj),m⟩,
        by rintro ⟨_,m⟩; exact m⟩
  change (t ρ).run ;; CSL.branch Raw.isTrue (l ρ).run (Raw.onFalse (r ρ).run) = _
  rw [ez,split,seq_both]; rfl

/-- Matching one integer input uses only equality and constants.
A single integer type check covers every invalid input. -/
private def sampleOp (i j : Int) (v w : Value Loc) : Raw.Expr Loc :=
  Raw.letIn
    (Raw.intOp (fun _ _ => .int 0) (Raw.project true (Raw.val w))
      (Raw.project false (Raw.val w))) fun _ =>
  Raw.ifThenElse (Raw.equal (Raw.val w) (Raw.val (.pair (.int i) (.int j))))
    (Raw.val v) Raw.diverge

private theorem sample_all (op : Int → Int → Value Loc) (u v : Value Loc) :
    (match u,v with
     | .int i,.int j => Raw.val (op i j)
     | _,_ => Raw.fault).run =
     choice (fun ij : Int × Int =>
       (sampleOp ij.1 ij.2 (op ij.1 ij.2) (.pair u v)).run) := by
  have failed (k : Value Loc → Raw.Expr Loc) :
      Raw.letIn Raw.fault k = Raw.fault := by
    apply Raw.Expr.ext
    funext x a z; apply propext
    rw [Raw.let_run,seq,extend_apply,Outcome.bind_mem]
    change ((z = none ∧ none = (none : Option (Row Loc))) ∨
      (∃ y : Row Loc, some y = none ∧ _)) ↔ z = none
    simp
  have all : choice (fun _ : Int × Int => (Raw.fault (Loc := Loc)).run) = Raw.fault.run := by
    funext x a z
    exact propext ⟨by rintro ⟨_,m⟩; exact m,fun m => ⟨(0,0),m⟩⟩
  cases u <;> cases v <;>
    simp only [sampleOp,Raw.project_pair,ite_true,Bool.false_eq_true,ite_false,
      Raw.intOp,Raw.let_val,Raw.equal,Raw.binary_val,Raw.if_bool,failed,all]
  funext x a z; apply propext
  rename_i i j
  constructor
  · intro p
    unfold choice
    exact ⟨(i,j),by simpa using p⟩
  · rintro ⟨⟨m,n⟩,h⟩
    by_cases eq : (i,j) = (m,n)
    · cases eq; simpa using h
    · simp only [Prod.mk.injEq] at eq
      simp [eq] at h
      exact h.elim

private theorem let_choices [Nonempty I] (x : Raw.Expr Loc) (k : Value Loc → Raw.Expr Loc)
    (ks : I → Value Loc → Raw.Expr Loc) (h : ∀ v, (k v).run = choice (fun i => (ks i v).run)) :
    (Raw.letIn x k).run = choice (fun i => (Raw.letIn x (ks i)).run) := by
  have m : (input fun v => (k v).run) = choice (fun i => input fun v => (ks i v).run) := by
    funext y; simp only [input,h]; rfl
  rw [Raw.let_run,m,Raw.seq_choice]; rfl

private theorem sampled_intOp (op : Int → Int → Value Loc) (a b : Raw.Expr Loc) :
    (Raw.intOp op a b).run = choice (fun ij : Int × Int =>
      (Raw.letIn (Raw.binary Value.pair a b)
        (sampleOp ij.1 ij.2 (op ij.1 ij.2))).run) := by
  have e (k : Value Loc → Raw.Expr Loc) : Raw.letIn (Raw.binary Value.pair a b) k =
      Raw.letIn b (fun v => Raw.letIn a fun u => k (.pair u v)) := by
    simp only [Raw.binary,Raw.let_assoc,Raw.let_val]
  simp only [e]
  let f (v u : Value Loc) : Raw.Expr Loc :=
    match u,v with
    | .int i,.int j => Raw.val (op i j)
    | _,_ => Raw.fault
  let g (ij : Int × Int) (v u : Value Loc) : Raw.Expr Loc :=
    sampleOp ij.1 ij.2 (op ij.1 ij.2) (.pair u v)
  have inner (v) := let_choices a (f v) (fun ij => g ij v) (fun u => sample_all op u v)
  exact let_choices b (fun v => Raw.letIn a (f v)) (fun ij v => Raw.letIn a (g ij v)) inner

/-- The existing least fixed point is generated by finite compositions
of conditionals. The test and body can have independent choices at each
iteration, with their effects run under the same policy. -/
private theorem Span.loop (test : Span B t) (body : Span B e)
    (bot : Span B (fun _ => Raw.diverge)) (done : Span B (fun _ => Raw.val .unit))
    (seq : ∀ u v, B u → B v → B (fun ρ => Raw.letIn (u ρ) fun _ => v ρ))
    (cond : ∀ a u v, B a → B u → B v →
      B (fun ρ => Raw.ifThenElse (a ρ) (u ρ) (v ρ))) :
    Span B (fun ρ => Raw.whileDo (t ρ) (e ρ)) := by
  let it : Nat → Family Loc := Nat.rec (fun _ => Raw.diverge)
    (fun _ k ρ => Raw.ifThenElse (t ρ) (Raw.letIn (e ρ) (fun _ => k ρ)) (Raw.val .unit))
  have finite (n) : Span B (it n) := by
    induction n with
    | zero => exact bot
    | succ n ih => exact test.branch (body.bind ih (fun ρ _ => ρ) seq) done cond
  apply Span.merge it finite
  intro ρ
  exact (Raw.while_approximants (t ρ) (e ρ) (fun n => (it n ρ).run) rfl (fun _ => rfl)).2

/-- These are operations on denotations. The integer check returns
zero on every valid argument. No arbitrary integer function, choice or
loop is required in this finite list. -/
private def primitives (Loc : Type) [InfiniteLoc Loc] :
    List (Nat → Family Loc → Family Loc → Family Loc → Family Loc) :=
  [fun n _ _ _ ρ => Raw.val (ρ n),
   fun _ _ _ _ _ => Raw.val .unit,
   fun n _ _ _ _ => Raw.val (.int (.ofNat n)),
   fun n _ _ _ _ => Raw.val (.int (.negSucc n)),
   fun _ _ _ _ _ => Raw.val (.bool true),
   fun _ _ _ _ _ => Raw.val (.bool false),
   fun _ _ _ _ _ => Raw.fault,
   fun n a b _ => bindAt n a b,
   fun _ a b _ ρ => Raw.letIn (a ρ) fun v => b (fun _ => v),
   fun _ a b _ ρ => Raw.letIn (a ρ) fun _ => b ρ,
   fun _ a b _ ρ => Raw.binary Value.pair (a ρ) (b ρ),
   fun _ a _ _ ρ => Raw.project true (a ρ),
   fun _ a _ _ ρ => Raw.project false (a ρ),
   fun _ a _ _ ρ => Raw.ref (a ρ),
   fun _ a _ _ ρ => Raw.load (a ρ),
   fun _ a _ _ ρ => Raw.release (a ρ),
   fun _ a b _ ρ => Raw.store (a ρ) (b ρ),
   fun _ a b _ ρ => Raw.equal (a ρ) (b ρ),
   fun _ a b _ ρ => Raw.intOp (fun _ _ => .int 0) (a ρ) (b ρ),
   fun _ a b c ρ => Raw.ifThenElse (a ρ) (b ρ) (c ρ)]

private theorem generated_ops :
    ∀ op ∈ primitives Loc, ∀ n a b c, Generated a → Generated b → Generated c →
      Generated (op n a b c) := by
  simp only [primitives,List.forall_mem_cons]
  exact ⟨fun n _ _ _ _ _ _ => .var n,
    fun _ _ _ _ _ _ _ => .unit,fun n _ _ _ _ _ _ => .int (.ofNat n),
    fun n _ _ _ _ _ _ => .int (.negSucc n),
    fun _ _ _ _ _ _ _ => .bool true,fun _ _ _ _ _ _ _ => .bool false,
    fun _ _ _ _ _ _ _ => .fault,fun n _ _ _ a b _ => .letIn n a b,
    fun _ _ _ _ a b _ => .invoke a b,fun _ _ _ _ a b _ => .thenDo a b,
    fun _ _ _ _ a b _ => .pair a b,fun _ _ _ _ a _ _ => .project true a,
    fun _ _ _ _ a _ _ => .project false a,fun _ _ _ _ a _ _ => .ref a,
    fun _ _ _ _ a _ _ => .load a,fun _ _ _ _ a _ _ => .release a,
    fun _ _ _ _ a b _ => .store a b,fun _ _ _ _ a b _ => .equal a b,
    fun _ _ _ _ a b _ => .arith (fun _ _ => 0) a b,fun _ _ _ _ a b c => .ite a b c,
    fun _ m => by cases m⟩

private theorem small_basis (Loc : Type) [InfiniteLoc Loc] :
    ∃ B : Family Loc → Prop, (∃ f : Nat → Family Loc,
        (∀ n, Generated (f n)) ∧ ∀ e, B e → ∃ i, f i = e) ∧
      B (fun _ => Raw.diverge) ∧
      ∀ op ∈ primitives Loc, ∀ n a b c, B a → B b → B c → B (op n a b c) := by
  let bot : Family Loc := fun _ => Raw.diverge
  obtain ⟨f,all,⟨i,d⟩,closed⟩ :=
    enumerate_closure bot (primitives Loc) (P := Generated) .diverge generated_ops
  refine ⟨fun e => ∃ i, f i = e,⟨f,all,fun _ m => m⟩,⟨i,d⟩,?_⟩
  rintro op m n _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact closed op m n x y z

private theorem spans (bot : B (fun _ => Raw.diverge))
    (closed : ∀ op ∈ primitives Loc, ∀ n a b c, B a → B b → B c → B (op n a b c))
    (gen : Generated e) : Span B e := by
  simp only [primitives,List.forall_mem_cons] at closed
  obtain ⟨slot,one,nat,neg,yes,no,failed,bind,call,seq,pack,fst,snd,
    new,read,drop,write,eq,check,cond,_⟩ := closed
  have lit (v : Int) : B (fun _ => Raw.val (.int v)) := by
    cases v with
    | ofNat n => exact nat n _ _ _ bot bot bot
    | negSucc n => exact neg n _ _ _ bot bot bot
  have bit (b : Bool) : B (fun _ => Raw.val (.bool b)) := by
    cases b
    · exact no 0 _ _ _ bot bot bot
    · exact yes 0 _ _ _ bot bot bot
  have unit := Span.one (one 0 _ _ _ bot bot bot)
  have app {l r} (u : B l) (v : B r) := call 0 _ _ _ u v bot
  have thenDo {l r} (u : B l) (v : B r) := seq 0 _ _ _ u v bot
  have pair {l r} (hl : Span B l) (hr : Span B r) :
      Span B (fun ρ => Raw.binary Value.pair (l ρ) (r ρ)) :=
    hl.binary hr (Raw.binary Value.pair) (fun v => CSL.ret (fun u => .pair u v))
      (fun _ _ => rfl) (fun _ _ a b => pack 0 _ _ _ a b bot)
  have op {l r} (hl : Span B l) (hr : Span B r) (f : Int → Int → Value Loc)
      (constants : ∀ i j, B (fun _ => Raw.val (f i j))) :
      Span B (fun ρ => Raw.intOp f (l ρ) (r ρ)) := by
    refine Span.merge (fun ij : Int × Int => fun ρ =>
      Raw.letIn (Raw.binary Value.pair (l ρ) (r ρ)) (sampleOp ij.1 ij.2 (f ij.1 ij.2)))
      ?_ (fun ρ => sampled_intOp f _ _)
    rintro ⟨i,j⟩
    have v := slot 0 _ _ _ bot bot bot
    have test := check 0 _ _ _ (fst 0 _ _ _ v bot bot) (snd 0 _ _ _ v bot bot) bot
    have cmp := eq 0 _ _ _ v (pack 0 _ _ _ (lit i) (lit j) bot) bot
    simp only [Raw.binary_val] at cmp
    have point : B (fun ρ => sampleOp i j (f i j) (ρ 0)) :=
      thenDo test (cond 0 _ _ _ cmp (constants i j) bot)
    exact (pair hl hr).bind (Span.one point) (fun _ v _ => v) (fun _ _ => app)
  induction gen with
  | var i => exact .one (slot i _ _ _ bot bot bot)
  | unit => exact unit
  | int v => exact .one (lit v)
  | bool b => exact .one (bit b)
  | diverge => exact .one bot
  | fault => exact .one (failed 0 _ _ _ bot bot bot)
  | letIn i _ _ a b =>
    exact a.bind b (fun ρ w j => if j = i then w else ρ j)
      (fun _ _ u v => bind i _ _ _ u v bot)
  | invoke _ _ a b => exact a.bind b (fun _ v _ => v) (fun _ _ => app)
  | thenDo _ _ a b => exact a.bind b (fun ρ _ => ρ) (fun _ _ => thenDo)
  | choices _ hs => exact Span.merge _ hs (fun _ => rfl)
  | pair _ _ a b => exact pair a b
  | project flag _ a =>
    apply a.unary (Raw.project flag) _ (fun _ => rfl)
    intro u t
    cases flag
    · exact snd 0 _ _ _ t bot bot
    · exact fst 0 _ _ _ t bot bot
  | «ref» _ a =>
    exact a.unary Raw.ref (input alloc) (fun _ => rfl)
      (fun _ u => new 0 _ _ _ u bot bot)
  | load _ a =>
    exact a.unary Raw.load (input CSL.read) (fun _ => rfl)
      (fun _ u => read 0 _ _ _ u bot bot)
  | release _ a =>
    exact a.unary Raw.release (input CSL.free) (fun _ => rfl)
      (fun _ u => drop 0 _ _ _ u bot bot)
  | store _ _ a b =>
    exact a.binary b Raw.store (fun w => input (fun p => CSL.write p w))
      (fun _ _ => rfl) (fun _ _ u v => write 0 _ _ _ u v bot)
  | equal _ _ a b =>
    exact a.binary b Raw.equal
      (fun v => CSL.ret (fun u => .bool (decide (u = v))))
      (fun _ _ => rfl) (fun _ _ u v => eq 0 _ _ _ u v bot)
  | arith f _ _ a b => exact op a b (fun i j => .int (f i j)) (fun _ _ => lit _)
  | cmp f _ _ a b => exact op a b (fun i j => .bool (f i j)) (fun _ _ => bit _)
  | ite _ _ _ a b c => exact a.branch b c (cond 0)
  | loop _ _ a b => exact a.loop b (.one bot) unit (fun _ _ => thenDo) (cond 0)


/-- One countable family suffices, uniformly over all first-order unary
clients. Below is pointwise inclusion, also on faults. No enumeration
of addresses, allocators, choice indices or integer functions is used. -/
theorem unary_basis (Loc : Type) [InfiniteLoc Loc] :
    ∃ u : Nat → Var → Expr Loc, ∀ (k : Var → Expr Loc) x a z,
      fromInput k x a z ↔
        ∃ i, Below (fromInput (u i)) (fromInput k) ∧ fromInput (u i) x a z := by
  obtain ⟨B,⟨f,g,incl⟩,bot,closed⟩ := small_basis Loc
  let c (i : Nat) : Comp Loc := input fun v => (f i (fun _ => v)).run
  have built (i) : ∃ k, c i = fromInput k :=
    (generated_unary_iff _).mpr ⟨_,g i,rfl⟩
  obtain ⟨u,defu⟩ := Classical.axiomOfChoice built
  refine ⟨u,?_⟩
  intro k x a z
  obtain ⟨e,h,eq⟩ := (generated_unary_iff (fromInput k)).mp ⟨k,rfl⟩
  obtain ⟨I,_,t,p,q⟩ := spans bot closed h
  have rep (y : Row Loc) (b : Allocator Loc) (w) : fromInput k y b w ↔
      ∃ j, (t j (fun _ => y.1)).run y b w := by
    rw [eq]; simp only [input,q,choice]
  constructor
  · intro hit
    obtain ⟨j,m⟩ := (rep x a z).mp hit
    obtain ⟨i,d⟩ := incl _ (p j)
    refine ⟨i,?_,?_⟩
    · intro y b w r
      apply (rep y b w).mpr
      refine ⟨j,?_⟩
      rw [← defu i] at r
      change (f i (fun _ => y.1)).run y b w at r
      rw [d] at r
      exact r
    · rw [← defu i]
      change (f i (fun _ => x.1)).run x a z
      rw [d]
      exact m
  · rintro ⟨i,sub,w⟩
    exact sub x a z w

end
end CSL.HeapLang
