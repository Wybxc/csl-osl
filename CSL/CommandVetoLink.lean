import CSL.CommandVetoTest

/-! A necessary and sufficient local acceptance criterion for
substitution in the complete managed audit. Only the test wiring
needs a reserved root. All suffixes see the original policy. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {n : Nat}
  {lib : (Fin n → Loc) → Cmd Loc} {c k : Cmd Loc} {P : HCtx Loc}

/-- All accepted services can be used after the same initial
review. Equality holds before the suffix can consult the allocator. -/
theorem veto_same (d : Loc) (old : Value Loc) (risk : Program k)
    (contract : let A := fun b => Upper (Atom (fun h =>
      releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool b)))
      ∀ b, Triple (A b) k (Plus (A b) (A false)))
    (made : Program c) (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r)))))
    {s} (m : Resource (pt (.loc d) old) P s) {h} (i : s.has h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    auditedLog x y z (c ;; k) h = auditedLog x y z (c ;; veto x y) h := by
  intro x y z
  have reference : Program (veto x y) := veto_source.program (fun j => if j = 0 then q else r)
  exact (postpone_veto d made risk check contract m i).trans
    (postpone_veto d made reference check (veto_contract q r) m i).symm

private theorem with_skips (x y z : Value Loc) (k : Cmd Loc) :
    (auditedLog x y z (Cmd.skip ;; k) ;; Cmd.skip) = auditedLog x y z k := by
  have e : (Cmd.skip ;; k) = k := by
    funext h a o
    exact propext (seq_single _ (fun _ => Iff.rfl) o)
  rw [e]
  funext h
  change (auditedLog x y z k h >>= pure) = _
  exact bind_pure _

/-- Two tests on one root, looking only at the decision and the
size of the final heap, characterize replacement by the reference
veto after *every* conforming review and before *every* suffix.
The reviewer can make collective progress. Neither its port set
nor the old content of any deployment root is constrained. -/
theorem veto_link_iff (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (src : Source lib) (ι : Fin n → Loc) (ports : ∀ i, ι i ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let A := fun b => Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))
    let I := fun b => Resource (pt z old) (A b)
    let O := fun b => Resource (pt z (.bool b)) (Upper (Atom (fun h => ∃ p v, pt p v h)))
    let audit := auditedLog x y z (lib ι)
    (Triple (I true) audit (Plus (O true) (O false)) ∧ Triple (I false) audit (O false)) ↔
      ∀ (P : HCtx Loc) (c : Cmd Loc), Program c →
        Triple P c (Upper (Atom (releasable x y))) →
        ∀ (p : Loc) (w : Value Loc) (tail : Cmd Loc) (Q : HCtx Loc),
          let J := Resource (pt (.loc p) w) P
          Triple J (auditedLog x y (.loc p) (c ;; lib ι) ;; tail) Q ↔
            Triple J (auditedLog x y (.loc p) (c ;; veto x y) ;; tail) Q := by
  intro x y z A I O audit
  constructor
  · intro tests P c made check p w tail Q J
    have ok := (veto_test_iff qr qd rd src ι ports (recorded_one x) (fun _ => id) old).mp tests
    have same {s} (m : J s) {h} (i : s.has h) :=
      congrArg (extend tail) (veto_same p w (src.program ι) ok made check m i)
    exact ⟨fun t => t.congr fun _ m _ i => same m i,
      fun t => t.congr fun _ m _ i => (same m i).symm⟩
  · intro link
    let ρ := fun j : Fin 2 => if j = 0 then q else r
    have apart : ∀ i, ρ i ≠ d := by intro i; unfold ρ; split <;> assumption
    have reference := (veto_test_iff qr qd rd veto_source ρ apart (recorded_one x)
      (fun _ => id) old).mpr (veto_contract q r)
    have unit (b : Bool) (Q : HCtx Loc) :
        Triple (I b) audit Q ↔ Triple (I b) (auditedLog x y z (veto x y)) Q := by
      have shape : Triple (A b) Cmd.skip (Upper (Atom (releasable x y))) :=
        (skip_spec _).weaken fun _ m => upper_atom.mpr fun _ j => (upper_atom.mp m j).1
      have test := link (A b) Cmd.skip .skip shape d old Cmd.skip Q
      simpa only [with_skips] using test
    exact ⟨(unit true _).mpr reference.1,(unit false _).mpr reference.2⟩

end
end CSL.Cmd.Settlement
