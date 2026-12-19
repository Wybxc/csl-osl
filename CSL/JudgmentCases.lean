import CSL.Scope
import CSL.Bind
import CSL.Control

/-! Reading the rules at the level of first-order source expressions. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {A B C : Ctx Loc}

/-- Both replies are still required after the lexical let. -/
theorem choose_identity (m n : Int) :
    [csl| UnitAtom (Loc := Loc) emp ⊢ let: y := {choose (int m) (int n)} in y :
      Plus (u. u = .int m ∧ emp) (v. v = .int n ∧ emp)] := by
  have h : [csl| UnitAtom (Loc := Loc) emp ⊢ {choose (int m) (int n)} :
      Plus (u. u = .int m ∧ emp) (v. v = .int n ∧ emp)] := by
    rw [choose_run]
    exact Triple.coin _ _
  exact h.bind (Triple.identity _)

-- A separate library call works for every symbolic body.
example (e d : Var → Expr Loc)
    (first : [csl| x : A ⊢ {e x} : B]) (next : [csl| y : B ⊢ {d y} : C]) :
    [csl| x : A ⊢ {invoke d (e x)} : C] :=
  first.bind next

/-- The output type of a load need not retain the pointer. -/
example (w : Value Loc) :
    [csl| p : Upper (v. v ↦ w) ⊢ !p : Upper (r. r = w ∧ ∃ q, q ↦ w)] :=
  load_input w

/-- Here the address is needed again. Only the intermediate type
mentions a pair. The program reads the cell only once. -/
theorem consume_cell (w : Value Loc) :
    [csl| p : Upper (v. v ↦ w) ⊢ let: y := !p in Free p ;; y : (r. r = w ∧ emp)] := by
  have read : [csl| p : Upper (v. v ↦ w) ⊢ (p,!p) :
      Upper (z. ∃ q, z = .pair q w ∧ q ↦ w)] := load_pair w
  have drop : [csl| (p,y) : Upper (z. ∃ q, z = .pair q w ∧ q ↦ w) ⊢
      Free p ;; y : (r. r = w ∧ emp)] := by
    rw [atom_emp]
    apply (release_saved w).congr
    intro r s x hx
    obtain ⟨q,h,_⟩ := upper_atom.mp s hx
    rcases x with ⟨u,g⟩
    change u = _ at h
    subst u
    simp only [fromInput,input,letIn,bindAt,project,var,Raw.project_pair,Raw.let_val,
      ite_true,Bool.false_eq_true,ite_false,Nat.zero_ne_one,thenDo,release]
    rfl
  exact read.bindPair drop

theorem temporary (n : Int) :
    [csl| UnitAtom (Loc := Loc) emp ⊢
      let: p := ref #n in let: y := !p in Free p ;; y : (r. r = .int n ∧ emp)] := by
  have make : [csl| UnitAtom (Loc := Loc) emp ⊢ ref #n : Upper (v. v ↦ .int n)] := by
    rw [unit_emp]
    change Triple _ (Raw.ref (Raw.val (.int n))).run _
    rw [Raw.ref_val]
    exact Triple.alloc _ _
  exact make.bind (consume_cell _)

/-- Keep an input pointer just until its old contents have been read. -/
theorem read_at (p w : Value Loc) :
    [csl| q : (v. v = p ∧ p ↦ w) ⊢ (q,!q) : (z. z = .pair p w ∧ p ↦ w)] := by
  rw [fromInput_pair]
  apply ((Triple.read p w p).bind (Triple.retAt w (pt p w) (Value.pair p))).congr
  intro r a x m
  obtain ⟨h,_⟩ := (a x).mp m
  rcases x with ⟨v,g⟩; change v = p at h; subst v
  change _ = ((Raw.load (Raw.val p)).run (p,g) >>= CSL.ret (Value.pair p))
  rw [Raw.load_val]; rfl

/-- The write returns unit. The lexical variable still supplies the
old value even after the heap and the current result both change. -/
theorem replace_at (p w : Value Loc) (n : Int) :
    [csl| (q,y) : (z. z = .pair p w ∧ p ↦ w) ⊢ q <- #n ;; y :
      (v. v = w ∧ p ↦ .int n)] := by
  apply ((Triple.write p w (.int n) (.pair p w)).bind
    (Triple.retAt .unit (pt p (.int n)) (fun _ => w))).congr
  intro r a x m
  obtain ⟨h,_⟩ := (a x).mp m
  rcases x with ⟨v,g⟩; change v = _ at h; subst v
  simp only [fromInput,input,letIn,bindAt,project,var,Raw.project_pair,Raw.let_val,
    ite_true,Bool.false_eq_true,ite_false,Nat.zero_ne_one,thenDo,store,int]
  change _ = (Raw.letIn (Raw.store (Raw.val p) (Raw.val (.int n))) (fun _ => Raw.val w)).run _
  rw [Raw.seq_run,Raw.store_val]
  rfl

theorem exchange (p w : Value Loc) (n : Int) :
    [csl| q : (v. v = p ∧ p ↦ w) ⊢ let: y := !q in q <- #n ;; y :
      (v. v = w ∧ p ↦ .int n)] :=
  (read_at p w).bindPair (replace_at p w n)

-- Scope and parsing regressions. The result type cannot refer to the
-- program binder. Neither input binder of a pair may shadow the other.
example (P : Ctx Loc) : [csl| x : P ⊢ x : P] := by
  fail_if_success
    let _ : Prop := [csl| x : P ⊢ x : (v. v = x)]
  fail_if_success
    let _ : Prop := [csl| (x,x) : P ⊢ x : P]
  exact Triple.identity P

example : ((_. emp) : Ctx Loc) = Atom (Loc := Loc) (fun _ => emp) := rfl
example (w : Value Loc) : (p. p ↦ w) = Atom (fun p => pt p w) := rfl
example (w : Value Loc) : ((r. r = w) : Ctx Loc) = Atom (fun v _ => v = w) := rfl
example (f : Value Loc → Value Loc) : f .unit = (f .unit) := rfl
example (x : Row Loc) : x.1 = (x.1) := rfl
example : (fun x : Nat ↦ x) 0 = 0 := rfl

-- Both branches really occur. The outputs are checked jointly.
example (p : Value Loc) :
    [csl| q : Plus (v. v = p ∧ p ↦ .bool true) (v. v = p ∧ p ↦ .bool false)
      ⊢ if: (let: b := !q in q <- #false ;; b) then #1 else #0 :
      Plus (r. r = .int 1 ∧ p ↦ .bool false) (r. r = .int 0 ∧ p ↦ .bool false)] :=
  clear_branch p

end
end CSL.HeapLang
