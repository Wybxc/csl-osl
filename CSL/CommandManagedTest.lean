import CSL.CommandLogClient
import CSL.CommandLogRequirement
import CSL.CommandOpening

/-! Testing the real client with one pre-existing root, no supplied
destination and no observation of the final addresses or values. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {q r d : Loc}
  {P : HCtx Loc} {lib : (Fin n → Loc) → Cmd Loc}

theorem root_unreachable {ι : Fin n → Loc} {h : Heap Loc} {xs : List Loc}
    (ports : ∀ i, ι i ∈ xs) (dx : d ∉ xs) (bound : within xs h) :
    ¬ Reachable ι h d := by
  intro path
  cases path with
  | port i => exact dx (ports i)
  | @load p _ _ value =>
    have px := (bound p _ value).1
    let j := fun x => if x = d then p else x
    have fix : ∀ x ∈ xs, j x = x := fun x m => ite_eq_right (show x ≠ d from fun e => dx (e ▸ m))
    have same : j d = d := Value.loc.inj ((bound p _ value).2 j fix)
    exact dx ((show p = d by simpa [j] using same) ▸ px)

/-- Only the final size is checked. Reflecting the allocated prefix
excludes the old root address as a target. For recovery we only
need one placement per input, so we can avoid that address too. -/
theorem managed_required (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    {old : Value Loc}
    (test : Triple (Resource (pt (.loc d) old) P)
      (managedLog (.loc q) (.loc r) (.loc d) (lib ι)) (Upper (Atom twoCells))) :
    Triple P (lib ι) (Upper (Atom (releasable (.loc q) (.loc r)))) := by
  let z := Value.loc d
  let tail := logTo (.loc q) (.loc r) (load (val z)) ;; [cmd| free(*z) ;; *z := #()]
  let G := fun h => ∃ a, ¬ tail h a none ∧ ∀ g, tail h a (some g) → twoCells g
  have flat : Triple (Resource (pt z old) P)
      (([cmd| *z := alloc(#())] ;; lib ι) ;; tail) (Upper (Atom twoCells)) := by
    unfold managedLog at test
    simpa only [seq_assoc,z,tail] using test
  have first := before_upper (F := G) flat (fun _ m a _ safe all =>
    ⟨a,safe,fun g j => upper_atom.mp m (all g j)⟩)
  have hidden : P ⊢ᶜ Upper (Atom (fun h => ¬ Reachable ι h d)) := by
    intro s p
    apply upper_atom.mpr
    intro h i
    obtain ⟨_,_,_,ports,dx,bound⟩ := upper_atom.mp (room p) i
    exact root_unreachable ports dx bound
  apply recover_decisions old src ι room (src.test_supplied ι hidden first)
  rintro g t qd qt rd rt dt ptr val ⟨a,safe,finish⟩
  exact closed_log_needs qr qd qt rd rt dt ptr val a safe finish

theorem evidence_two (x z : Value Loc) :
    retryEvidence x z ⊢ᶜ Upper (Atom twoCells) := by
  intro s m
  apply upper_atom.mpr
  intro h i
  rcases upper_atom.mp m.1 i with p|⟨_,p⟩ <;> exact ⟨_,_,_,_,p⟩

/-- Any nonempty domain of old root values works. It may consist of
only one dangling address. The same condition on the reviewer alone
characterizes both the size test and the full logging contract. -/
theorem managed_iff {F : HProp Loc} (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (one : ∃ u, F (Heap.cell d u)) (only : ∀ h, F h → ∃ u, pt (.loc d) u h) :
    let client := managedLog (.loc q) (.loc r) (.loc d) (lib ι)
    let check := Triple P (lib ι) (Upper (Atom (releasable (.loc q) (.loc r))))
    (Triple (Resource F P) client (retryEvidence (.loc q) (.loc d)) ↔ check) ∧
    (Triple (Resource F P) client (Upper (Atom twoCells)) ↔ check) := by
  intro client check
  have enough : check → Triple (Resource F P) client (retryEvidence (.loc q) (.loc d)) :=
    fun t => (managed_reused d (src.program ι) t).strengthen (resource_left only)
  have necessary : Triple (Resource F P) client (Upper (Atom twoCells)) → check := by
    intro test
    obtain ⟨u,allow⟩ := one
    apply managed_required qr src ι room (old := u)
    apply Triple.strengthen test
    apply resource_left
    intro h cell
    rw [pt_loc] at cell
    rwa [cell]
  exact ⟨⟨fun t => necessary (t.weaken (evidence_two _ _)),enough⟩,
    ⟨necessary,fun t => (enough t).weaken (evidence_two _ _)⟩⟩

end
end CSL.Cmd.Settlement
