import CSL.CommandSlotContents
import CSL.CommandReviewSlot
import CSL.CommandReviewReserved

/-! A recycled publication slot may contain stale data correlated with
the request. Testing the same code with a unit slot is exact through
publication, including the final clear of the receipt. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {P : HCtx Loc} {c : Cmd Loc}

theorem stamp_read (q r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Plus (Atom (decision x y k true)) (Atom (decision x y k false)))
      (stamp x y) (Upper (Atom (fun g => ∃ w, [operand| **x] g = some w))) := by
  intro x y
  have bound : Plus (Atom (decision x y k true)) (Atom (decision x y k false)) ⊢ᶜ
      Upper (Atom (fun h => ∃ v, decision x y k v h)) :=
    fun _ m => upper_atom.mpr (fun h i => (decision_cases m h).mp i)
  apply Triple.strengthen _ bound
  apply each
  rintro h ⟨v,d⟩ a
  obtain ⟨b,o⟩ := a.ready (Heap.cell q .unit)
  refine ⟨?_,⟨_,(stamp_step d a _).mpr ⟨b,o,rfl⟩⟩,?_⟩
  · intro e
    obtain ⟨_,_,bad⟩ := (stamp_step d a _).mp e
    contradiction
  · intro g m
    obtain ⟨j,u,eq⟩ := (stamp_step d a _).mp m
    cases Option.some.inj eq
    have ne : j ≠ q := by rintro rfl; simpa using a.clear u
    exact ⟨.bool v,by simp [load,val,x,Heap.get_other _ _ ne]⟩

/-- The test may use any fixed initial contents. Even formulas about
the entire final heap group are preserved. No t-free wiring premise
is needed, since the slot stays occupied on both sides. -/
theorem reuse_status (made : Program c)
    (check : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false)))) (t : Loc) (u : Value Loc) (R : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (fun f => ∃ w, pt z w f) P) (c ;; (stamp x y ;; publish x z)) R ↔
      Triple (Resource (pt z u) P) (c ;; (stamp x y ;; publish x z)) R := by
  intro x y z
  have gen : Program (stamp x y) := stamp_source.program (fun i => if i = 0 then q else r)
  have read : ReadOnly [operand| **x] := .load (.load (.val _))
  rw [← seq_assoc]
  exact write_then_iff (k := [cmd| **x := #()]) (made.seq gen)
    (check.bind (stamp_read q r k)) t u read (fun _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

/-- Even the reviewer that can compare with the status address
delivers the entire product on this arbitrary collection of slots. -/
theorem delay_reused (qt : q ≠ t) (r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (fun f => ∃ w, pt z w f) (reviews x y k))
      ((review x ;; delay x y z) ;; (stamp x y ;; publish x z)) (issued x z) := by
  intro x y z
  let ι := fun i : Fin 3 => if i = 0 then q else if i = 1 then r else t
  exact (reuse_status (delay_source.program ι) (delay_spec q r t k) t .unit _).mpr
    (delay_full qt r k)

end
end CSL.Cmd.Settlement
