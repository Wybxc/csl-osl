import CSL.CommandRead
import CSL.CommandSource

/-! Which addresses can a read-only expression use as a pointer?
Only a declared entry or a finite chain of pointer-valued loads.
The last address need not be allocated. Pair contents are compared
as data. There is no projection operation in this command language. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {ι : Fin n → Loc}
  {h g : Heap Loc} {p q : Loc} {e : (Fin n → Loc) → Expr Loc}

inductive Reachable (ι : Fin n → Loc) (h : Heap Loc) : Loc → Prop where
  | port (i : Fin n) : Reachable ι h (ι i)
  | load {p q : Loc} : Reachable ι h p → h.get p = some (.loc q) → Reachable ι h q

private theorem pointer_of {r : Loc}
    (m : Literal (Value.loc r) ∨ (∃ i, Value.loc r = .loc (ι i)) ∨
      ∃ p, Reachable ι h p ∧ h.get p = some (.loc r)) : Reachable ι h r := by
  rcases m with t|⟨i,t⟩|⟨_,b,t⟩
  · cases t
  · rw [Value.loc.inj t]
    exact .port i
  · exact b.load t

/-- Even a value containing nested pointers has a source. With no
pair construction or projection on dynamic data, a nonliteral result
can only be an entry or a complete value read from a reachable cell. -/
theorem Operand.origin {v : Value Loc} (t : Operand e) (m : e ι h = some v) :
    Literal v ∨ (∃ i, v = .loc (ι i)) ∨ ∃ p, Reachable ι h p ∧ h.get p = some v := by
  induction t generalizing v with
  | lit l => cases Option.some.inj m; exact .inl l
  | port i => exact .inr (.inl ⟨i,(Option.some.inj m).symm⟩)
  | load _ ih =>
    obtain ⟨p,r,k⟩ := load_iff.mp m
    have valid : ∃ j, p = .loc j := by
      obtain ⟨_,_,_,_,f,_⟩ := k
      exact pt_address f
    obtain ⟨j,rfl⟩ := valid
    exact .inr (.inr ⟨j,pointer_of (ih r),load_cell k⟩)
  | equal =>
    obtain ⟨_,_,_,_,rfl⟩ := equal_iff.mp m
    exact .inl (.bool _)
  | arith =>
    obtain ⟨_,_,_,_,rfl⟩ := arith_iff.mp m
    exact .inl (.int _)
  | less =>
    obtain ⟨_,_,_,_,rfl⟩ := less_iff.mp m
    exact .inl (.bool _)
  | select _ _ _ _ l r =>
    rcases select_iff.mp m with ⟨_,u⟩|⟨_,u⟩
    · exact l u
    · exact r u

/-- Every chain is usable, including a pointer to an absent cell. -/
theorem reachable_iff :
    Reachable ι h p ↔ ∃ e, Operand e ∧ e ι h = some (.loc p) := by
  constructor
  · intro r
    induction r with
    | port i => exact ⟨_,.port i,rfl⟩
    | load _ hit ih =>
      obtain ⟨d,u,v⟩ := ih
      exact ⟨_,.load u,by simp [load,v,hit]⟩
  · rintro ⟨d,t,u⟩
    exact pointer_of (t.origin u)

/-- Agreement on the reachable cells suffices for both success and
failure. No access to unreachable cells is needed. -/
theorem Operand.agree (t : Operand e) (same : ∀ p, Reachable ι h p → h.get p = g.get p) :
    e ι h = e ι g := by
  induction t with
  | lit | port => rfl
  | @load d u ih =>
    simp only [Cmd.load,← ih]
    cases k : d ι h with
    | none => rfl
    | some v =>
      cases v with
      | loc p => exact same p (reachable_iff.mpr ⟨d,u,k⟩)
      | _ => rfl
  | equal _ _ l r => simp only [Cmd.equal,l,r]
  | arith _ _ _ l r => simp only [Cmd.arith,l,r]
  | less _ _ l r => simp only [Cmd.less,l,r]
  | select _ _ _ i l r => simp only [Cmd.select,i,l,r]

/-- Overwriting an existing cell with a computed value, or freeing it,
cannot give access to an old address that was out of reach. -/
theorem Reachable.put {v : Option (Value Loc)} {r : Loc}
    (x : Reachable ι (h.put p v) r)
    (old : ∀ q, v = some (.loc q) → Reachable ι h q) :
    Reachable ι h r := by
  induction x with
  | port i => exact .port i
  | @load s t _ u ih =>
    by_cases b : s = p
    · subst s; exact old t ((Heap.get_put ..).symm.trans u)
    · rw [Heap.get_other _ _ b] at u
      exact ih.load u

/-- A fresh cell contains a value from the old heap and the slot is
overwritten with its address. Only that address can become newly usable. -/
theorem Reachable.alloc {r : Loc} {v : Value Loc}
    (x : Reachable ι ((h.put q (some v)).put p (some (.loc q))) r)
    (old : ∀ s, v = .loc s → Reachable ι h s) :
    Reachable ι h r ∨ r = q := by
  induction x with
  | port i => exact .inl (.port i)
  | @load s t _ u ih =>
    by_cases b : s = p
    · subst s; rw [Heap.get_put] at u
      exact .inr (Value.loc.inj (Option.some.inj u)).symm
    rw [Heap.get_other _ _ b] at u
    by_cases d : s = q
    · subst s
      rw [Heap.get_put] at u
      exact .inl (old t (Option.some.inj u))
    rw [Heap.get_other _ _ d] at u
    exact .inl ((ih.resolve_right d).load u)

/-- Characterization for a constant *denotation*, independent of arity.
An address hidden in a constant pair is also ruled out. -/
theorem constant_iff (v : Value Loc) (n : Nat) :
    Operand (fun _ : Fin n → Loc => val v) ↔ Literal v := by
  refine ⟨fun t => ?_,Operand.lit⟩
  have atPort (p : Loc) : Literal v ∨ v = .loc p := by
    rcases t.origin (ι := fun _ => p) (h := Heap.emp) (v := v) rfl with l|⟨_,l⟩|⟨_,_,l⟩
    · exact .inl l
    · exact .inr l
    · simp at l
  obtain ⟨p,_⟩ := InfiniteLoc.fresh (Loc := Loc) []
  obtain ⟨q,d⟩ := InfiniteLoc.fresh [p]
  rcases atPort p with u|rfl
  · exact u
  · exact (atPort q).resolve_right fun e => d (by simp [Value.loc.inj e])

/-- With one root holding non-pointer data, even another cell named
inside a pair cannot be reached by a chain of loads. -/
theorem root_only {v : Value Loc} (data : ∀ q, v ≠ .loc q) :
    Reachable (fun _ : Fin 1 => p) (Heap.cell p v) q ↔ q = p := by
  refine ⟨fun r => ?_,by rintro rfl; exact .port 0⟩
  induction r with
  | port _ => rfl
  | load _ m ih =>
    rw [ih,Heap.get_cell] at m
    exact (data _ (Option.some.inj m)).elim

end
end CSL.Cmd
