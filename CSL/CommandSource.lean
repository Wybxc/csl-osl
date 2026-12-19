import CSL.Command

/-! A common, statically declared address interface. At arity n the
parameters are supplied once when instantiating a command. After that
the command still runs on a heap alone. The raw Program judgment proves
locality even for larger languages. It is insufficient for this interface. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}

/-- A constant in source code cannot contain an address, even in a pair. -/
inductive Literal : Value Loc → Prop where
  | unit : Literal .unit
  | bool (b) : Literal (.bool b)
  | int (i) : Literal (.int i)
  | pair {x y} : Literal x → Literal y → Literal (.pair x y)

/-- The only way to name an address in the text is to use a declared
parameter. Loads can still return arbitrary values. -/
inductive Operand : ((Fin n → Loc) → Expr Loc) → Prop where
  | lit {v} : Literal v → Operand (fun _ => val v)
  | port (i : Fin n) : Operand (fun ι => val (.loc (ι i)))
  | load {p} : Operand p → Operand (fun ι => load (p ι))
  | equal {e f} : Operand e → Operand f → Operand (fun ι => equal (e ι) (f ι))
  | arith (op) {e f} : Operand e → Operand f → Operand (fun ι => arith op (e ι) (f ι))
  | less {e f} : Operand e → Operand f → Operand (fun ι => less (e ι) (f ι))
  | select {t e f} : Operand t → Operand e → Operand f →
      Operand (fun ι => select (t ι) (e ι) (f ι))

/-- One construction for all instantiations. For an arbitrary nonempty
choice, every alternative is itself uniform in the very same ports. -/
inductive Source : ((Fin n → Loc) → Cmd Loc) → Prop where
  | skip : Source (fun _ => Cmd.skip)
  | diverge : Source (fun _ => diverge)
  | store {d e} : Operand d → Operand e → Source (fun ι => store (d ι) (e ι))
  | alloc {d e} : Operand d → Operand e → Source (fun ι => alloc (d ι) (e ι))
  | free {d} : Operand d → Source (fun ι => free (d ι))
  | seq {c k} : Source c → Source k → Source (fun ι => c ι ;; k ι)
  | choice {J : Type} [Nonempty J] {cs : J → _} : (∀ j, Source (cs j)) →
      Source (fun ι => choice (fun j => cs j ι))
  | branch {t c k} : Operand t → Source c → Source k →
      Source (fun ι => branch (t ι) (c ι) (k ι))
  | loop {t c} : Operand t → Source c → Source (fun ι => loop (t ι) (c ι))

theorem Source.either {c k : (Fin n → Loc) → Cmd Loc} (l : Source c) (r : Source k) :
    Source (fun ι => CSL.either (c ι) (k ι)) := by
  have lift : (fun ι => CSL.either (c ι) (k ι)) =
      (fun ι => CSL.choice (fun i : Bool => (cond i c k) ι)) := by
    funext ι
    unfold CSL.either
    congr 1
    funext i; cases i <;> rfl
  rw [lift]
  exact Source.choice (cs := fun i : Bool => cond i c k) (by intro i; cases i <;> assumption)

theorem Operand.readOnly {e : (Fin n → Loc) → Expr Loc} (he : Operand e)
    (ι : Fin n → Loc) : ReadOnly (e ι) := by
  induction he with
  | lit _ | port _ => exact .val _
  | load _ u => exact .load u
  | equal _ _ l r => exact .equal l r
  | arith op _ _ l r => exact .arith op l r
  | less _ _ l r => exact .less l r
  | select _ _ _ t l r => exact .select t l r

theorem Source.program {c : (Fin n → Loc) → Cmd Loc} (hc : Source c)
    (ι : Fin n → Loc) : Program (c ι) := by
  induction hc with
  | skip => exact .skip
  | diverge => exact .diverge
  | store d e => exact .store (d.readOnly ι) (e.readOnly ι)
  | alloc d e => exact .alloc (d.readOnly ι) (e.readOnly ι)
  | free d => exact .free (d.readOnly ι)
  | seq _ _ l r => exact .seq l r
  | choice _ ih => exact .choice ih
  | branch t _ _ l r => exact .branch (t.readOnly ι) l r
  | loop t _ ih => exact .loop (t.readOnly ι) ih

/-- Static wiring only chooses from the client's declared entries.
It may drop, duplicate or permute them. -/
theorem Operand.reindex {m : Nat} {e : (Fin n → Loc) → Expr Loc} (he : Operand e)
    (w : Fin n → Fin m) : Operand (fun ι : Fin m → Loc => e (ι ∘ w)) := by
  induction he with
  | lit u => exact .lit u
  | port i => exact .port (w i)
  | load _ u => exact .load u
  | equal _ _ l r => exact .equal l r
  | arith op _ _ l r => exact .arith op l r
  | less _ _ l r => exact .less l r
  | select _ _ _ t l r => exact .select t l r

/-- Link an already certified library without examining its implementation
or any actual address. No disjointness of the entry cells follows. -/
theorem Source.reindex {m : Nat} {c : (Fin n → Loc) → Cmd Loc} (hc : Source c)
    (w : Fin n → Fin m) : Source (fun ι : Fin m → Loc => c (ι ∘ w)) := by
  induction hc with
  | «skip» => exact .skip
  | diverge => exact .diverge
  | store d e => exact .store (d.reindex w) (e.reindex w)
  | alloc d e => exact .alloc (d.reindex w) (e.reindex w)
  | free d => exact .free (d.reindex w)
  | seq _ _ l r => exact .seq l r
  | @choice J inst cs _ ih =>
    exact .choice (cs := fun j ι => cs j (ι ∘ w)) ih
  | branch t _ _ l r => exact .branch (t.reindex w) l r
  | loop t _ ih => exact .loop (t.reindex w) ih

/-- Build the existing admission proof by following the command.
Resolve the loop and binary choice before unfolding them to a general
choice. A separately verified library can supply a source proof as a hypothesis. -/
scoped macro "cmd_source" : tactic =>
  `(tactic| (
    repeat' first
      | assumption
      | apply Source.either
      | apply Source.loop
      | constructor
      | intro
    done))

end
end CSL.Cmd
