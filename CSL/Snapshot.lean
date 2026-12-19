import CSL.Lexical
import CSL.Reserve

/-! Does the entire ordinary contract theory determine contracts in
which the caller retains its argument? A single fixed precondition does
not suffice. Here the input group can be changed for the test. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

private theorem pair_fault (f : Var → Expr Loc) (x : Row Loc) (a : Allocator Loc) :
    fromInput (fun u => pair (var u) (f u)) x a none ↔ fromInput f x a none := by
  rw [fromInput_pair]
  change (fromInput f ;; ret (Value.pair x.1)) x a none ↔ _
  rw [seq_fault]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_,_,h⟩)
  · exact h
  · cases h

private theorem pair_exit (f : Var → Expr Loc) (x z : Row Loc) (a : Allocator Loc) :
    fromInput (fun u => pair (var u) (f u)) x a (some z) ↔
      ∃ y, fromInput f x a (some y) ∧ z = (.pair x.1 y.1,y.2) := by
  rw [fromInput_pair]
  change (fromInput f ;; ret (Value.pair x.1)) x a (some z) ↔ _
  rw [seq_normal]
  exact exists_congr fun _ => and_congr_right fun _ => Option.some.injEq _ _ |>.to_iff

/-- Change the precondition once, independently of the program and the
postcondition. The cell at p stores the original input. Decoding collects
all input/output pairs together. It never requires every input to return. -/
theorem pair_contract (p : Loc) :
    ∃ pack : Value Loc → Row Loc → Row Loc,
      (∀ w x, (pack w x).2.get p = some w) ∧
      (∀ w x y, pack w x = pack w y → x = y) ∧
      ∀ (f : Var → Expr Loc) (P Q : Ctx Loc),
        Triple P (fromInput fun x => pair (var x) (f x)) Q ↔
          Triple (fun u => ∃ r, P r ∧ u = r.image fun x => pack x.1 x)
            (fromInput f) (fun s => ∃ t, Q t ∧ ∀ z, t.has z ↔
              ∃ w y, z = (Value.pair w y.1,y.2) ∧ s.has (pack w y)) := by
  obtain ⟨pack,tag,inj,fault,push,pull⟩ := reserve_cell p
  refine ⟨pack,tag,inj,?_⟩
  intro f P Q
  let inputRow := fun x : Row Loc => pack x.1 x
  let paired := fromInput fun x => pair (var x) (f x)
  let agree := fun (x : Row Loc) (a b : Allocator Loc) =>
    ∀ z, fromInput f (inputRow x) b z ↔
      ∃ y, fromInput f x a (some y) ∧ z = some (pack x.1 y)
  have same (X Y : Collect Loc)
      (toY : ∀ a x, X a (some x) → ∃ b, Y b (some (inputRow x)) ∧ agree x a b)
      (toX : ∀ b u, Y b (some u) → ∃ a x, X a (some x) ∧ u = inputRow x ∧ agree x a b)
      (z : Row Loc) :
      observe (extend paired X) (some z) ↔
        ∃ w y, z = (Value.pair w y.1,y.2) ∧ observe (extend (fromInput f) Y) (some (pack w y)) := by
    constructor
    · rintro ⟨a,run⟩
      obtain ⟨x,hx,h⟩ := step.mp run
      obtain ⟨y,e,rfl⟩ := (pair_exit f x z a).mp h
      obtain ⟨b,u,d⟩ := toY a x hx
      exact ⟨x.1,y,rfl,b,step.mpr ⟨_,u,(d _).mpr ⟨y,e,rfl⟩⟩⟩
    · rintro ⟨w,y,rfl,b,run⟩
      obtain ⟨u,hu,h⟩ := step.mp run
      obtain ⟨a,x,hx,rfl,d⟩ := toX b u hu
      obtain ⟨v,e,eq⟩ := (d _).mp h
      have eq := Option.some.inj eq
      have key : w = x.1 := Option.some.inj (by rw [← tag w y,eq,tag])
      subst w
      cases inj _ _ _ eq
      exact ⟨a,step.mpr ⟨x,hx,(pair_exit f x _ a).mpr ⟨_,e,rfl⟩⟩⟩
  constructor
  · rintro t Y ⟨_,hy,r,hr,rfl⟩
    obtain ⟨_,hs,_⟩ := t.run (spread_sees r) hr
    have safe (x) (hx : r.has x) (a) : ¬ fromInput f x a none :=
      fun bad => step_safe hs (x := x) (a := a) ⟨x,hx,rfl⟩ ((pair_fault f x a).mpr bad)
    let X : Collect Loc := fun a z =>
      ∃ x b, r.has x ∧ z = some x ∧ Y b (some (inputRow x)) ∧ agree x a b
    have fromY (b u) (hu : Y b (some u)) :
        ∃ a x, X a (some x) ∧ u = inputRow x ∧ agree x a b := by
      obtain ⟨x,hx,rfl⟩ := seen hy hu
      obtain ⟨a,link⟩ := pull b x.1
      have d : agree x a b := link f x (safe x hx a)
      exact ⟨a,x,⟨x,b,hx,rfl,hu,d⟩,rfl,d⟩
    have toY (a x) (hu : X a (some x)) : ∃ b, Y b (some (inputRow x)) ∧ agree x a b := by
      obtain ⟨v,b,_,eq,u,d⟩ := hu
      cases Option.some.inj eq
      exact ⟨b,u,d⟩
    have hx : Sees X r := by
      constructor
      · rintro ⟨_,_,_,_,e,_⟩; contradiction
      · intro x; constructor
        · rintro ⟨_,v,_,h,e,_⟩; cases Option.some.inj e; exact h
        · intro m
          obtain ⟨b,h⟩ := origin hy (x := inputRow x) ⟨x,m,rfl⟩
          obtain ⟨a,link⟩ := pull b x.1
          exact ⟨a,x,b,m,rfl,h,link f x (safe x m a)⟩
    obtain ⟨s,run,post⟩ := t.run hx hr
    have eq := same X Y toY fromY
    have live : ∃ u, observe (extend (fromInput f) Y) (some u) := by
      obtain ⟨z,h⟩ := s.live
      obtain ⟨w,y,_,o⟩ := (eq z).mp ((run.mem z).mpr h)
      exact ⟨_,o⟩
    refine ⟨⟨_,live⟩,⟨safe_extend hy ?_,fun _ => Iff.rfl⟩,s,post,
      fun z => (run.mem z).symm.trans (eq z)⟩
    intro b u hu bad
    obtain ⟨a,x,_,rfl,d⟩ := fromY b u hu
    obtain ⟨_,_,e⟩ := (d _).mp bad; contradiction
  · rintro t X ⟨r,hx,hr⟩
    obtain ⟨_,hs,_⟩ := t.run (spread_sees (r.image inputRow)) ⟨r,hr,rfl⟩
    have safe (x) (hx : r.has x) (a) : ¬ fromInput f x a none :=
      fun bad => step_safe hs (x := inputRow x) (a := .allFree)
        ⟨_,⟨x,hx,rfl⟩,rfl⟩ (fault f x a x.1 bad)
    let Y : Collect Loc := fun b z =>
      ∃ a x, X a (some x) ∧ z = some (inputRow x) ∧ agree x a b
    have fromX (a x) (m : X a (some x)) : ∃ b, Y b (some (inputRow x)) ∧ agree x a b := by
      obtain ⟨b,link⟩ := push a
      have d : agree x a b := link x.1 f x (safe x (seen hx m) a)
      exact ⟨b,⟨a,x,m,rfl,d⟩,d⟩
    have toX (b u) (m : Y b (some u)) :
        ∃ a x, X a (some x) ∧ u = inputRow x ∧ agree x a b := by
      obtain ⟨a,x,h,e,d⟩ := m
      exact ⟨a,x,h,Option.some.inj e,d⟩
    have hy : Sees Y (r.image inputRow) := by
      constructor
      · rintro ⟨_,_,_,_,e,_⟩; contradiction
      · intro u; constructor
        · rintro ⟨b,h⟩
          obtain ⟨_,x,m,e,_⟩ := toX b u h
          exact ⟨x,seen hx m,e⟩
        · rintro ⟨x,m,rfl⟩
          obtain ⟨a,h⟩ := origin hx m
          obtain ⟨b,k,_⟩ := fromX a x h
          exact ⟨b,k⟩
    obtain ⟨s,run,u,q,e⟩ := t.run hy ⟨r,hr,rfl⟩
    refine ⟨u,⟨safe_extend hx ?_,?_⟩,q⟩
    · intro a x hit bad
      exact safe x (seen hx hit) a ((pair_fault f x a).mp bad)
    · intro z
      rw [e]
      apply (same X Y fromX toX z).trans
      exact exists_congr fun w => exists_congr fun y => and_congr_right fun _ => run.mem _

/-- Either projection is policy-insensitive, including on malformed inputs. -/
theorem project_blind (b : Bool) :
    Blind (fromInput (Loc := Loc) fun z => project b (var z)) := by
  rintro ⟨v,h⟩ a c
  change (Raw.project b (Raw.val v)).run (v,h) a = (Raw.project b (Raw.val v)).run (v,h) c
  rw [Raw.project,Raw.let_val]
  cases v <;> rfl

/-- The first projection hands back the argument and discards the
result. The second recovers the ordinary library call. -/
theorem project_after_pair (b : Bool) (f : Var → Expr Loc) :
    fromInput (fun x => [heap| (x,{f x})]) ;; fromInput (fun z => project b (var z)) =
      if b then fromInput (fun x => [heap| {f x} ;; x]) else fromInput f := by
  rw [fromInput_pair]
  funext x
  change ((fromInput f ;; ret (Value.pair x.1)) ;; fromInput (fun z => project b (var z))) x = _
  rw [seq_assoc]
  have eq : ret (Value.pair x.1) ;; fromInput (fun z => project b (var z)) =
      (ret (fun y => if b then x.1 else y) : Comp Loc) := by
    funext y
    change (pure (Value.pair x.1 y.1,y.2) >>= fromInput (fun z => project b (var z))) = _
    rw [pure_bind]
    change (Raw.project b (Raw.val (.pair x.1 y.1))).run _ = _
    rw [Raw.project_pair]; rfl
  rw [eq]
  cases b with
  | true => rfl
  | false =>
    change (fromInput f x >>= pure) = fromInput f x
    rw [bind_pure]

/-- Quantifying over all preconditions is essential. In one direction
we change the precondition. The converse keeps it fixed. -/
theorem pair_theory (f g : Var → Expr Loc) :
    (∀ P Q, Triple P (fromInput f) Q → Triple P (fromInput g) Q) ↔
    (∀ P Q, Triple P (fromInput fun x => pair (var x) (f x)) Q →
      Triple P (fromInput fun x => pair (var x) (g x)) Q) := by
  constructor
  · intro h P Q t
    obtain ⟨p,_⟩ := InfiniteLoc.fresh (Loc := Loc) []
    obtain ⟨_,_,_,bridge⟩ := pair_contract p
    exact (bridge g P Q).mpr (h _ _ ((bridge f P Q).mp t))
  · intro h P Q t
    have snd (e : Var → Expr Loc) :
        fromInput (fun x => [heap| (x,{e x})]) ;; fromInput (fun z => [heap| Snd z]) =
          fromInput e := project_after_pair false e
    rw [← snd f] at t
    obtain ⟨M,u,v⟩ := t.cut_of_blind (project_blind false)
    rw [← snd g]
    exact (h P M u).bind v

/-- Ordinary theory inclusion is exactly preservation of lexical clients
justified by a public cut after retaining the argument. -/
theorem all_lexical_iff (f g : Var → Expr Loc) :
    (∀ P Q, Triple P (fromInput f) Q → Triple P (fromInput g) Q) ↔
    ∀ (P : Ctx Loc) (k : Var → Var → Expr Loc) (d : Var → Expr Loc) (Q : Ctx Loc),
      (∀ e : Var → Expr Loc, fromInput (fun x => letIn (e x) (k x)) =
        fromInput (fun x => pair (var x) (e x)) ;; fromInput d) →
      HasCut P (fromInput fun x => pair (var x) (f x)) (fromInput d) Q →
      Triple P (fromInput fun x => letIn (g x) (k x)) Q := by
  rw [pair_theory]
  exact forall_congr' fun P => lexical_replacement P f g

end
end CSL.HeapLang
