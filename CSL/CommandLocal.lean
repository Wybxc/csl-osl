import CSL.CommandRules

/-! Transport local simulation along the unit embedding. This embedding
is a proof device. The command denotation, including its sequencing,
has no value coordinate. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {e f : Expr Loc} {c k : Cmd Loc}

def lift (c : Cmd Loc) : Comp Loc := fun x =>
  c x.2 >>= fun h => pure (Value.unit,h)

theorem lift_mem (c : Cmd Loc) (x : Row Loc) (a : Allocator Loc) (z) :
    lift c x a z ↔ (z = none ∧ c x.2 a none) ∨
      ∃ h, c x.2 a (some h) ∧ z = some (Value.unit,h) := Iff.rfl

@[simp] theorem lift_fault (c : Cmd Loc) (x : Row Loc) (a : Allocator Loc) :
    lift c x a none ↔ c x.2 a none := by simp [lift_mem]

@[simp] theorem lift_some (c : Cmd Loc) (x : Row Loc) (a : Allocator Loc) (y : Row Loc) :
    lift c x a (some y) ↔ c x.2 a (some y.2) ∧ y.1 = .unit := by
  rw [lift_mem]
  constructor
  · rintro (⟨u,_⟩|⟨h,m,u⟩)
    · contradiction
    · cases Option.some.inj u
      exact ⟨m,rfl⟩
  · rintro ⟨m,u⟩
    exact .inr ⟨_,m,congrArg some (Prod.ext u rfl)⟩

theorem lift_seq (c k : Cmd Loc) : lift (c ;; k) = lift c ;; lift k := by
  funext x
  simp only [lift,seq,extend,bind_assoc,pure_bind]

theorem lift_choice {J : Type} (c : J → Cmd Loc) :
    lift (choice c) = choice (fun j => lift (c j)) := by
  funext x a z
  apply propext
  cases z <;> simp [choice,lift_some,lift_fault,exists_and_right]

/-- Read-only operands can be evaluated using just the old primitives.
The temporary value is confined to one command. -/
private def probe (e : Expr Loc) : Comp Loc := fun x _ z =>
  z = (e x.2).map (fun v => (v,x.2))

private theorem probe_use (e : Expr Loc) (d : Value Loc → Comp Loc) (x : Row Loc)
    (a : Allocator Loc) (z) :
    (probe e ;; input d) x a z ↔
    match e x.2 with
    | none => z = none
    | some v => d v (v,x.2) a z := by
  change ((probe e x a >>= fun y => input d y a) z) ↔ _
  cases u : e x.2 <;> simp [Outcome.bind_mem,probe,input,u]

private theorem probe_val (v : Option (Value Loc)) : Prog (probe (Loc := Loc) fun _ => v) := by
  cases v with
  | none => exact Prog.read .unit
  | some v => exact Prog.constVal v

private theorem probe_binary (he : Prog (probe e)) (hf : Prog (probe f))
    (op : Value Loc → Value Loc → Option (Value Loc)) :
    Prog (probe (fun h => do let x ← e h; let y ← f h; op x y)) := by
  let d := fun x y => probe (fun _ => op x y)
  have eq : probe (fun h => do let x ← e h; let y ← f h; op x y) =
      probe e ;; input (fun x => probe f ;; input (d x)) := by
    funext x a z
    apply propext
    rw [probe_use]
    cases u : e x.2 with
    | none => simp [probe,u]
    | some v =>
      simp only [probe_use]
      cases w : f x.2 <;> simp [d,probe,u,w]
  rw [eq]
  exact he.seq (.input fun x => hf.seq (.input fun y => probe_val _))

private theorem probe_read (p : Value Loc) : probe (load (val p)) = read p := by
  funext ⟨v,h⟩ a z
  cases p with
  | loc q =>
    cases u : h.get q with
    | none => simp [probe,load,val,u,read,access_missing u]
    | some w => simp [probe,load,val,u,read_hit u]
  | _ => rfl

private theorem probe_program (he : ReadOnly e) : Prog (probe e) := by
  induction he with
  | val v => exact probe_val (some v)
  | @load p _ ih =>
    have eq : probe (load p) = probe p ;; input read := by
      funext x a z
      apply propext
      rw [probe_use]
      cases u : p x.2 with
      | none => simp [probe,load,u]
      | some v => simp [← probe_read,probe,load,val,u]
    rw [eq]
    exact ih.seq (.input Prog.read)
  | equal _ _ left right =>
    exact probe_binary left right (fun x y => some (.bool (decide (x = y))))
  | arith op _ _ left right =>
    exact probe_binary left right (fun x y => match x,y with
      | .int i,.int j => some (.int (op i j))
      | _,_ => none)
  | @select t e f _ _ _ test yes no =>
    let next : Value Loc → Comp Loc := fun v =>
      match v with
      | .bool true => probe e
      | .bool false => probe f
      | _ => probe (fun _ => none)
    have eq : probe (select t e f) = probe t ;; input next := by
      funext x a z
      apply propext
      rw [probe_use]
      cases u : t x.2 with
      | none => simp [probe,select,u]
      | some v =>
        cases v with
        | bool b => cases b <;> simp [probe,select,u,next]
        | _ => simp [probe,select,u,next]
    rw [eq]
    apply test.seq
    apply Prog.input
    intro v
    cases v with
    | bool b => cases b <;> assumption
    | _ => exact probe_val none
  | less _ _ left right =>
    exact probe_binary left right (fun x y => match x,y with
      | .int i,.int j => some (.bool (decide (i < j)))
      | _,_ => none)

/-- A successful read-only expression keeps its value on every disjoint
extension. A failed read can become valid, so there is no converse. -/
theorem ReadOnly.frame {h g : Heap Loc} {w : Value Loc} (ok : ReadOnly e)
    (d : h.disj g) (hit : e h = some w) : e (h.join g) = some w := by
  have sim := (probe_program ok).simulates .allFree (.unit,h) g d (by simp [probe,hit])
  have run := (sim.1 (y := (w,h)) (by simp [probe,hit])).2
  cases u : e (h.join g) <;> simp [probe,attach,u] at run ⊢
  exact run.symm

private theorem operand_program (he : ReadOnly e) (d : Value Loc → Cmd Loc)
    (ok : ∀ v, Prog (lift (d v)))
    (equation : ∀ h a z, c h a z ↔
      match e h with
      | none => z = none
      | some v => d v h a z) : Prog (lift c) := by
  have eq : lift c = probe e ;; input (fun v => lift (d v)) := by
    funext x a z
    apply propext
    rw [probe_use,lift_mem]
    cases u : e x.2 <;> simp [equation,u,lift_mem]
  rw [eq]
  exact (probe_program he).seq (.input ok)

theorem lift_store (p w : Value Loc) :
    lift (store (val p) (val w)) = CSL.write p w := by
  funext ⟨v,h⟩ a z
  apply propext
  cases p with
  | loc q =>
    cases u : h.get q <;> simp [lift_mem,store,slot,val,write,access,u]
  | _ => simp [lift_mem,store,slot,val,write,access]

theorem lift_free (p : Value Loc) : lift (free (val p)) = CSL.free p := by
  funext ⟨v,h⟩ a z
  apply propext
  cases p with
  | loc q =>
    cases u : h.get q <;> simp [lift_mem,free,slot,val,CSL.free,access,u]
  | _ => simp [lift_mem,free,slot,val,CSL.free,access]

/-- The initial read is essential. It checks that allocation cannot
create its own destination. -/
theorem lift_alloc (p w : Value Loc) :
    lift (alloc (val p) (val w)) =
      CSL.read p ;; (CSL.alloc w ;; input (fun b => write p b)) := by
  funext ⟨v,h⟩ a z
  apply propext
  cases p with
  | loc q =>
    cases u : h.get q with
    | none =>
      simp [lift_mem,alloc,slot,val,seq,extend_apply,Outcome.bind_mem,read,access,u]
    | some old =>
      simp only [lift_mem,alloc,val,slot_val q u,seq,extend_apply,Outcome.bind_mem,
        read_hit u,reduceCtorEq,Option.some.injEq,and_false,false_or,exists_eq_left]
      have fresh (b) (m : a.offers h b) :
          (h.put b (some w)).get q = some old := by
        have ne : q ≠ b := by rintro rfl; simp [a.clear m] at u
        exact (Heap.get_other h _ ne).trans u
      simp only [CSL.alloc,reduceCtorEq,and_false,exists_false,false_or,Option.some.injEq]
      constructor
      · rintro ⟨_,⟨b,m,rfl⟩,rfl⟩
        exact ⟨_,⟨b,m,rfl⟩,(access_hit (fresh b m) _ _ a _).mpr rfl⟩
      · rintro ⟨_,⟨b,m,rfl⟩,e⟩
        exact ⟨_,⟨b,m,rfl⟩,(access_hit (fresh b m) _ _ a _).mp e⟩
  | _ => simp [lift_mem,alloc,slot,val,seq,extend_apply,Outcome.bind_mem,read,access]


private theorem lift_skip : Prog (lift (skip (Loc := Loc))) := by
  have eq : lift (skip (Loc := Loc)) = constVal .unit := by
    funext x
    simp [lift,skip]
    rfl
  rw [eq]
  exact Prog.constVal _

private theorem lift_diverge : Prog (lift (diverge (Loc := Loc))) := by
  have eq : lift (diverge (Loc := Loc)) = bottom := by
    funext x a z
    apply propext
    simp [lift_mem,diverge,bottom]
  rw [eq]
  exact Prog.bottom

private theorem lift_branch (he : ReadOnly e) (u : Prog (lift c)) (v : Prog (lift k)) :
    Prog (lift (branch e c k)) := by
  have invalid : Prog (lift (Loc := Loc) (fun _ _ z => z = none)) := by
    have eq : lift (Loc := Loc) (fun _ _ z => z = none) = CSL.read .unit := by
      funext x a z
      apply propext
      apply (lift_mem (fun _ _ t => t = none) x a z).trans
      simp [read,access]
    rw [eq]
    exact Prog.read _
  apply operand_program he (fun b => branch (val b) c k)
  · intro b
    cases b with
    | bool b => cases b <;> assumption
    | _ => exact invalid
  · intro h a z
    cases g : e h <;> simp [branch,val,g]

/-- The raw constructors suffice for local simulation, even before
restricting address names at the source interface. -/
theorem Program.prog (hc : Program c) : Prog (lift c) := by
  induction hc with
  | skip => exact lift_skip
  | diverge => exact lift_diverge
  | @store p e hp he =>
    apply operand_program he (fun v => Cmd.store p (val v))
    · intro w
      apply operand_program hp (fun r => Cmd.store (val r) (val w))
      · intro r; rw [lift_store]; exact Prog.write _ _
      · intro h a z
        cases g : p h <;> simp [Cmd.store,slot,val,g]
    · intro h a z
      cases g : e h <;> simp [Cmd.store,val,g]
  | @free p hp =>
    apply operand_program hp (fun r => Cmd.free (val r))
    · intro r; rw [lift_free]; exact Prog.free _
    · intro h a z
      cases g : p h <;> simp [Cmd.free,slot,val,g]
  | @alloc p e hp he =>
    apply operand_program he (fun v => Cmd.alloc p (val v))
    · intro w
      apply operand_program hp (fun r => Cmd.alloc (val r) (val w))
      · intro r
        rw [lift_alloc]
        exact .seq (.read _) (.seq (.alloc _) (.input fun _ => .write _ _))
      · intro h a z
        cases g : p h <;> simp [Cmd.alloc,slot,val,g]
    · intro h a z
      cases g : e h <;> simp [Cmd.alloc,val,g]
  | seq _ _ u v => rw [lift_seq]; exact u.seq v
  | choice _ u => rw [lift_choice]; exact Prog.choice u
  | branch h _ _ u v => exact lift_branch h u v
  | loop h _ u =>
    rw [Cmd.loop,lift_choice]
    apply Prog.choice
    intro n
    induction n with
    | zero => exact lift_diverge
    | succ n ih =>
      apply lift_branch h _ lift_skip
      rw [lift_seq]
      exact u.seq ih

theorem Program.simulates (hc : Program c) (a : Allocator Loc) (h f : Heap Loc)
    (d : h.disj f) (ok : ¬ c h (a.down f) none) :
    (∀ ⦃g⦄, c h (a.down f) (some g) → g.disj f) ∧
    (∀ z, c (h.join f) a z ↔ ∃ g, c h (a.down f) (some g) ∧ z = some (g.join f)) := by
  have s := hc.prog.simulates a (.unit,h) f d (by simpa using ok)
  have step (g : Heap Loc) (m : c h (a.down f) (some g)) :=
    s.1 ((lift_some _ _ _ (.unit,g)).mpr ⟨m,rfl⟩)
  refine ⟨fun g m => (step g m).1,?_⟩
  intro z
  constructor
  · intro m
    cases z with
    | none => exact False.elim (s.safe ((lift_fault ..).mpr m))
    | some g =>
      obtain ⟨y,t,b⟩ := s.2 ((lift_some _ _ _ (.unit,g)).mpr ⟨m,rfl⟩)
      exact ⟨_,((lift_some ..).mp t).1,congrArg some (congrArg Prod.snd (Option.some.inj b))⟩
  · rintro ⟨g,m,rfl⟩
    exact ((lift_some ..).mp (step g m).2).1

end
end CSL.Cmd
