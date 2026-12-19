import CSL.CommandSource
import CSL.CommandRead

/-! With no declared input addresses there is no way to take a first
step into the heap. This includes allocating into an existing slot. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]
  {e : (Fin 0 → Loc) → Expr Loc} {c : (Fin 0 → Loc) → Cmd Loc}

private theorem inaccessible {x : Expr Loc} {h : Heap Loc}
    (u : ∀ p, x h ≠ some (.loc p)) : load x h = none ∧ slot x h = none := by
  cases k : x h with
  | none => simp [load,slot,k]
  | some v =>
    cases v with
    | loc p => exact (u p k).elim
    | _ => simp [load,slot,k]

theorem Operand.closed (g : Operand e) (ι : Fin 0 → Loc) (h f : Heap Loc) :
    e ι h = e ι f ∧ ∀ p, e ι h ≠ some (.loc p) := by
  induction g generalizing h f with
  | lit t => exact ⟨rfl,by intro p; cases t <;> simp [val]⟩
  | port i => exact Fin.elim0 i
  | load _ ih =>
    have u := (inaccessible (ih h f).2).1
    have v := (inaccessible (ih f h).2).1
    exact ⟨u.trans v.symm,by simp [u]⟩
  | equal _ _ l r =>
    refine ⟨by simp only [Cmd.equal,(l h f).1,(r h f).1],?_⟩
    intro p m
    obtain ⟨_,_,_,_,b⟩ := equal_iff.mp m
    contradiction
  | arith _ _ _ l r =>
    refine ⟨by simp only [Cmd.arith,(l h f).1,(r h f).1],?_⟩
    intro p m
    obtain ⟨_,_,_,_,b⟩ := arith_iff.mp m
    contradiction
  | less _ _ l r =>
    refine ⟨by simp only [Cmd.less,(l h f).1,(r h f).1],?_⟩
    intro p m
    obtain ⟨_,_,_,_,b⟩ := less_iff.mp m
    contradiction
  | select _ _ _ i l r =>
    refine ⟨by simp only [Cmd.select,(i h f).1,(l h f).1,(r h f).1],?_⟩
    intro p m
    rcases select_iff.mp m with ⟨_,u⟩|⟨_,u⟩
    · exact (l h f).2 p u
    · exact (r h f).2 p u

theorem Operand.no_slot (g : Operand e) (ι : Fin 0 → Loc) (h : Heap Loc) :
    slot (e ι) h = none := (inaccessible (g.closed ι h h).2).2

private def inert (k : Cmd Loc) :=
  ∃ ok bad : Prop, ∀ h a z, k h a z ↔ (z = some h ∧ ok) ∨ (z = none ∧ bad)

private theorem inert_skip : inert (Cmd.skip (Loc := Loc)) :=
  ⟨True,False,by intro h a z; simp [Cmd.skip,show (pure h : Collect Loc (Heap Loc)) a z ↔ z = some h from Iff.rfl]⟩

private theorem inert_seq {g k : Cmd Loc} (x : inert g) (y : inert k) : inert (g ;; k) := by
  obtain ⟨N,F,l⟩ := x
  obtain ⟨M,G,r⟩ := y
  refine ⟨N ∧ M,F ∨ (N ∧ G),?_⟩
  intro h a z
  cases z <;> simp [seq,extend_apply,Outcome.bind_mem,l,r] <;> grind

private theorem inert_choice {J : Type} {cs : J → Cmd Loc}
    (t : ∀ i, inert (cs i)) : inert (choice cs) := by
  obtain ⟨ok,p⟩ := Classical.axiomOfChoice t
  obtain ⟨bad,r⟩ := Classical.axiomOfChoice p
  refine ⟨∃ i, ok i,∃ i, bad i,?_⟩
  intro h a z
  cases z <;> simp [choice,r,exists_and_left]

private theorem inert_branch (ι : Fin 0 → Loc) (g : Operand e)
    {k l : Cmd Loc} (yes : inert k) (no : inert l) : inert (branch (e ι) k l) := by
  have t (h) := (g.closed ι h .emp).1
  have eq : branch (e ι) k l =
      match e ι .emp with
      | some (.bool true) => k
      | some (.bool false) => l
      | _ => (fun _ _ z => z = none : Cmd Loc) := by
    funext h
    rw [branch,t]
    cases e ι .emp with
    | none => rfl
    | some v =>
      cases v with
      | bool b => cases b <;> rfl
      | _ => rfl
  rw [eq]
  have bad : inert (fun _ _ z => z = none : Cmd Loc) := ⟨False,True,by simp⟩
  cases e ι .emp with
  | none => exact bad
  | some v =>
    cases v with
    | bool b => cases b <;> assumption
    | _ => exact bad

/-- Even an arbitrary nonempty choice can only combine these two
possibilities. Both may occur, or neither in case of pure divergence. -/
theorem Source.closed (t : Source c) (ι : Fin 0 → Loc) :
    ∃ ok bad : Prop, ∀ h a z, c ι h a z ↔ (z = some h ∧ ok) ∨ (z = none ∧ bad) := by
  change inert (c ι)
  induction t with
  | «skip» => exact inert_skip
  | diverge => exact ⟨False,False,by simp [Cmd.diverge]⟩
  | @store d v l _ =>
    refine ⟨False,True,?_⟩
    intro h a z
    cases q : v ι h <;> simp [Cmd.store,q,l.no_slot]
  | @alloc d v l _ =>
    refine ⟨False,True,?_⟩
    intro h a z
    cases q : v ι h <;> simp [Cmd.alloc,q,l.no_slot]
  | free d => exact ⟨False,True,by simp [Cmd.free,d.no_slot]⟩
  | seq _ _ l r => exact inert_seq l r
  | choice _ ih => exact inert_choice ih
  | branch g _ _ l r => exact inert_branch ι g l r
  | @loop d k g _ body =>
    have each (i) : inert (approx (d ι) (k ι) i) := by
      induction i with
      | zero => exact ⟨False,False,by simp [approx,Cmd.diverge]⟩
      | succ _ ih => exact inert_branch ι g (inert_seq body ih) inert_skip
    exact inert_choice each

end
end CSL.Cmd
