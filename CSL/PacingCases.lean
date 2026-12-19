import CSL.Pacing

/-! A fixed implementation can give arbitrarily large delays on different
requests. Even at one request, interchangeable implementations need not
share a depth. A partial wait may preserve progress and lose a decision. -/
namespace CSL.Receipt
noncomputable section
open HeapLang Counter
variable {Loc : Type} [InfiniteLoc Loc]

/-- Acceptance is immediate. A rejection arrives after a delay given
by the request number plus a fixed service overhead. -/
def lagged (d : Nat) (x : Var) : Expr Loc :=
  choose [heap| (#0,#true)] [heap| (x + #d,#false)]

theorem lagged_eval (d n : Nat) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (lagged d) (request n,h) a z ↔
      z = some (entry 0 true,h) ∨ z = some (entry (n+d) false,h) := by
  have fast : (Raw.binary Value.pair (Raw.val (.int 0)) (Raw.val (.bool true))).run
      (request n,h) a z ↔ z = some (entry 0 true,h) := by
    rw [Raw.binary_val]; rfl
  have slow : (Raw.binary Value.pair
      (Raw.intOp (fun i j => .int (i+j)) (Raw.val (.int n)) (Raw.val (.int d)))
      (Raw.val (.bool false))).run (request n,h) a z ↔ z = some (entry (n+d) false,h) := by
    rw [Raw.intOp_int,Raw.binary_val]
    rw [show (n : Int) + d = ((n+d : Nat) : Int) by omega]
    rfl
  constructor
  · rintro ⟨b,u⟩; cases b
    · exact .inr (slow.mp u)
    · exact .inl (fast.mp u)
  · rintro (u|u)
    · exact ⟨true,fast.mpr u⟩
    · exact ⟨false,slow.mpr u⟩

theorem lagged_service (d : Nat) : Service (fromInput (lagged (Loc := Loc) d)) where
  program := fromInput_prog _
  offer n := by
    have t : Triple (AtRow (request (Loc := Loc) n,Heap.emp))
        (either (constVal (entry 0 true)) (constVal (entry (n+d) false))) (replies emp) := by
      apply Triple.either
      · exact (Triple.const _ _).eachOut ⟨⟨0,rfl⟩,rfl⟩
      · exact (Triple.const _ _).eachOut ⟨⟨n+d,rfl⟩,rfl⟩
    apply t.congr
    intro _ p x u
    have eq : x = (request n,Heap.emp) := (p x).mp u
    subst x
    funext a z; apply propext
    rw [lagged_eval,either_eval]
    rfl

theorem lagged_cut (d n m : Nat) (h : Heap Loc) (a : Allocator Loc) (z) :
    fromInput (delayed (lagged d) (fun p => unroll (positive p) (spend p) m))
      (request n,h) a z ↔
      (0 < m ∧ z = some (entry 0 true,h)) ∨ (n+d < m ∧ z = some (entry (n+d) false,h)) := by
  rw [delayed_code,seq,extend_apply,Outcome.bind_mem]
  simp only [lagged_eval,reduceCtorEq,or_self,and_false,false_or]
  constructor
  · rintro ⟨y,u,g⟩
    rcases u with e | e <;> cases Option.some.inj e
    · exact .inl ((pace_finite ..).mp g)
    · exact .inr ((pace_finite ..).mp g)
  · rintro (u|u)
    · exact ⟨_,.inl rfl,(pace_finite ..).mpr u⟩
    · exact ⟨_,.inr rfl,(pace_finite ..).mpr u⟩

/-- A positive but insufficient depth preserves safety, heap cleanup
and progress. Both the stored and the returned decision are always yes. -/
theorem lagged_only_yes {d n m : Nat} (pos : 0 < m) (short : m ≤ n+d)
    (j : Loc) (old : Value Loc) :
    Triple (AtRow (before j old n))
      (client (delayed (lagged d) (fun p => unroll (positive p) (spend p) m)) j)
      (AtRow (after j n true)) := by
  rw [client_eq]
  unfold submit before
  apply Triple.dispatch
  have first : Triple (AtRow (before j old n))
      (fromInput (delayed (lagged d) (fun p => unroll (positive p) (spend p) m)))
      (AtRow (entry 0 true,Heap.cell j old)) := by
    apply Triple.point; intro a z
    rw [before,lagged_cut]
    simp [pos,Nat.not_lt.mpr short]
  exact (first.eachOut (q := reports (pt (Value.loc j) old) true)
    ⟨⟨0,rfl⟩,j,rfl,rfl⟩).bind (record_one j old n true)

/-- Exact cutoff for the full two-decision ledger contract. -/
theorem lagged_deadline (d n m : Nat) (j : Loc) (old : Value Loc) :
    Triple (AtRow (before j old n))
      (client (delayed (lagged d) (fun p => unroll (positive p) (spend p) m)) j)
      (logged j n) ↔ n+d < m := by
  constructor
  · intro t
    by_cases pos : 0 < m
    · apply Classical.byContradiction; intro no
      have yes := lagged_only_yes pos (Nat.le_of_not_lt no) j old
      obtain ⟨_,_,p,q⟩ := (yes.both t).test .allFree _ (fun _ => Iff.rfl)
      have bad : after j n false = after j n true :=
        (p _).mp ((q (after j n false)).mpr (.inr rfl))
      simp [after,entry] at bad
    · rw [client_eq] at t
      obtain ⟨y,run⟩ := t.progress .allFree (x := before j old n) (fun _ => Iff.rfl)
      change (fromInput (delayed (lagged d) (fun p => unroll (positive p) (spend p) m)) ;;
        record j (request n)) (request n,Heap.cell j old) _ (some y) at run
      obtain ⟨_,f,_⟩ := seq_normal.mp run
      rw [lagged_cut] at f
      exact f.elim (fun g => (pos g.1).elim) And.left
  · intro lt
    rw [client_eq]
    apply client_at (fromInput_prog _)
    apply ((lagged_service d).offer n).congr
    intro _ p x u
    have eq : x = (request n,Heap.emp) := (p x).mp u
    subst x
    funext a z; apply propext
    rw [lagged_eval,lagged_cut]
    simp [lt,show 0 < m by omega]

/-- The quantifiers over implementations and requests cannot be moved
inside the existential depth, even for a single ledger with no frame. -/
theorem no_uniform_depth (j : Loc) (old : Value Loc) (n d : Nat) :
    (¬ ∃ m, ∀ k : Var → Expr Loc, Service (fromInput k) →
      Triple (AtRow (before j old n))
        (client (delayed k (fun p => unroll (positive p) (spend p) m)) j) (logged j n)) ∧
    (¬ ∃ m, ∀ i, Triple (AtRow (before j old i))
        (client (delayed (lagged d) (fun p => unroll (positive p) (spend p) m)) j)
        (logged j i)) := by
  constructor
  · rintro ⟨m,h⟩
    have lt := (lagged_deadline m n m j old).mp (h _ (lagged_service m))
    omega
  · rintro ⟨m,h⟩
    have lt := (lagged_deadline d m m j old).mp (h m)
    omega

/-- The buffered implementation can actually issue every natural number,
including numbers not retained by any fixed truncation. -/
theorem buffered_eval (x : Row Loc) (a : Allocator Loc) (z) :
    buffered x a z ↔ ∃ (i : Nat) (b : Bool), z = some (entry i b,x.2) := by
  rw [buffered,choose_run,either_eval]
  have one (b : Bool) : (choices (fun i => issue i b)).run x a z ↔
      ∃ i, z = some (entry i b,x.2) := by
    apply exists_congr; intro i
    change (issue i b).run x a z ↔ _
    rw [issue_run]
    exact Scratch.hidden_eval _ _ id x a z
  rw [one,one]
  constructor
  · rintro (⟨i,e⟩|⟨i,e⟩)
    · exact ⟨i,true,e⟩
    · exact ⟨i,false,e⟩
  · rintro ⟨i,b,e⟩; cases b
    · exact .inr ⟨i,e⟩
    · exact .inl ⟨i,e⟩

/-- One outer test keeps exactly the direct implementation's replies.
The equality includes all faults and holds on any heap and policy. -/
theorem buffered_one :
    fromInput (delayed (fun _ => choose (choices (fun n => issue n true))
      (choices (fun n => issue n false))) (fun p => unroll (positive p) (spend p) 1)) =
      direct (Loc := Loc) := by
  rw [delayed_code,buffered_code]
  funext x a z; apply propext
  rw [seq,extend_apply,Outcome.bind_mem,direct,either_eval]
  simp only [buffered_eval,reduceCtorEq,exists_false,and_false,false_or]
  constructor
  · rintro ⟨y,⟨i,b,e⟩,g⟩
    cases Option.some.inj e
    obtain ⟨lt,rfl⟩ := (pace_finite ..).mp g
    have eq : i = 0 := by omega
    subst i
    cases b
    · exact .inr rfl
    · exact .inl rfl
  · rintro (t|t)
    · exact ⟨_,⟨0,true,rfl⟩,(pace_finite ..).mpr ⟨Nat.zero_lt_succ _,t⟩⟩
    · exact ⟨_,⟨0,false,rfl⟩,(pace_finite ..).mpr ⟨Nat.zero_lt_succ _,t⟩⟩

theorem buffered_one_client (n : Nat) (j : Loc) (old : Value Loc) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R)
      (client (delayed (fun _ => choose (choices (fun i => issue i true))
        (choices (fun i => issue i false))) (fun p => unroll (positive p) (spend p) 1)) j)
      (Sep (logged j n) R) := by
  rw [client_eq,buffered_one]
  exact direct_client j old n R

end
end CSL.Receipt
