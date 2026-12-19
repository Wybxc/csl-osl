import CSL.CommandVetoRange

/-! Moving the silent decision filter. A skipped call must be safe
on the suppressed inputs too: moving a wait past a fault is unsound. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : HCtx Loc} {c : Cmd Loc}
  {h : Heap Loc} {s : Group (Heap Loc)}

/-- The old and new tests may read different cells. The bit is
fixed only on the input contribution under consideration. Nothing
requires the particular input heap to make progress. -/
theorem postpone_wait {e f : Expr Loc} {v : Bool} (call : Triple P c Q)
    (before : P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool v))))
    (after : Q ⊢ᶜ Upper (Atom (fun h => f h = some (.bool v))))
    (p : P s) (i : s.has h) :
    (loop e Cmd.skip ;; c) h = (c ;; loop f Cmd.skip) h := by
  have obs := spread_sees (Loc := Loc) s
  obtain ⟨u,out,m⟩ := call.run obs p
  funext a o
  have ini : spread s a (some h) := ⟨h,i,rfl⟩
  apply propext
  cases v
  · have id (x : Expr Loc) (g : Heap Loc) (j : x g = some (.bool false)) :
        ∀ z, loop x Cmd.skip g a z ↔ z = some g := by
      rw [loop_unfold,branch,j]
      exact fun _ => Iff.rfl
    rw [seq_single _ (id _ _ (upper_atom.mp (before p) i))]
    have right {g} (j : c h a (some g)) := id _ _
      (upper_atom.mp (after m) ((exit_iff out g).mpr ⟨a,h,ini,j⟩)) o
    rw [seq,extend_apply,Outcome.bind_mem]
    constructor
    · intro n
      cases o with
      | none => exact .inl ⟨rfl,n⟩
      | some g => exact .inr ⟨g,n,(right n).mpr rfl⟩
    · rintro (⟨rfl,l⟩|⟨g,j,k⟩)
      · exact l
      · exact (right j).mp k ▸ j
  · have left := loop_no_exit before (skip_spec _) obs p ini
    simp only [seq,extend_apply,Outcome.bind_mem,step_safe out ini,and_false,false_or]
    constructor
    · rintro (⟨_,bad⟩|⟨_,bad,_⟩)
      · exact (left _ bad).elim
      · exact (left _ bad).elim
    · rintro ⟨g,j,k⟩
      have gone := loop_no_exit after (skip_spec _) out m (step.mpr ⟨h,ini,j⟩)
      exact (gone _ k).elim

namespace Settlement
variable {q r d : Loc} {old : Value Loc}

/-- The actual audit is safe on both classes and still reports the
original bit at its root. This permits filtering after the log, even
though one class of the input will become silent. -/
theorem wait_after_audit (d : Loc) (k : Int)
    (input : Resource (pt (.loc d) old) (reviews (.loc q) (.loc r) k) s)
    (i : s.has h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    auditedLog x y z (onlyDecision x true) h =
      (auditedLog x y z (review x) ;; [cmd| while: *z == #false do skip]) h := by
  intro x y z
  let start := [cmd| *z := alloc(#())] ;; review x
  let K := keepDecision x y z
  let wait := fun p : Value Loc => [cmd| while: *p == #false do skip]
  have run := (open_status d old _).bind
    (frame (review_layout q r k) (review_source.program (fun _ => q)) (statusSlot d))
  rw [resource_upper_atom] at run
  have localEq : (start ;; (wait x ;; K)) h = (start ;; (K ;; wait z)) h := by
    apply same_suffix run _ input i
    rintro _ ⟨g,f,cut,rfl,j,u⟩
    obtain ⟨v,read⟩ : ∃ v, g.get q = some (.bool v) := by
      rcases j with no|⟨_,yes⟩
      · exact ⟨false,load_one no⟩
      · exact ⟨true,load_cell yes⟩
    let B := Upper (Atom (fun l => releasable x y l ∧ l.get q = some (.bool v)))
    have first : Resource (statusSlot d) B (Group.one (g.join f)) := by
      unfold B
      rw [resource_upper_atom]
      exact upper_atom.mpr (by rintro _ rfl; exact ⟨g,f,cut,rfl,⟨j,read⟩,u⟩)
    have call := keep_outcomes (Q := B) (q := q) (r := r) d v
      (fun _ m => upper_atom.mpr fun _ j => (upper_atom.mp m j).1)
      (fun _ m => upper_atom.mpr fun _ j => (upper_atom.mp m j).2)
    apply postpone_wait (v := decide (v = false)) call _ _ first rfl
    · rintro u ⟨l,m,part,_⟩
      apply upper_atom.mpr
      intro h n
      obtain ⟨a,b,_,rfl,ok,_⟩ := part h n
      have r := Heap.join_owned (f := b) (upper_atom.mp m ok).2
      simp [equal,load,val,x,r]
    · intro u m
      exact upper_atom.mpr fun _ n => by simp [equal,load,val,z,decision_read m n]
  simpa only [start,wait,K,auditedLog,onlyDecision,seq_assoc,Bool.not_true] using localEq

/-- The comparison implementation only gets decisions from positive
scores. Its full-product postcondition is sharp. Reuse the direct
range proof by moving the waiting test and the choice to the end. -/
theorem single_public_iff (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (k : Int) (old : Value Loc) (R : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let L := retryOutcomes x
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    Triple (Resource (pt z old) (reviews x y k))
      (auditedLog x y z (onlyDecision x true ;; veto x y)) R ↔ (Sep marks L ⊢ᶜ R) := by
  intro x y z L marks
  refine ⟨?_,(single_origin_product q r d k old).weaken⟩
  intro test u m
  obtain ⟨l,p,call⟩ := mark_preimage d m
  have existsNo : ∃ f, Resource (pt z (.bool false)) L f := by
    have set := assign_upper z (.bool true) (.bool false) emp
      (d := val z) (e := val _) (fun _ _ => ⟨rfl,rfl⟩)
    rw [hsep_emp,hsep_emp] at set
    obtain ⟨f,_,j⟩ := (frame_left set (.store (.val _) (.val _)) L).run (spread_sees l) p
    exact ⟨f,j⟩
  obtain ⟨f,n⟩ := existsNo
  let wait := [cmd| while: *z == #false do skip]
  let reset := [cmd| choose(skip, *z := #false)]
  have late : Triple (· = l.union f) wait (· = l) := by
    let e := [operand| *z == #false]
    have delayed : (· = f) ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))) := by
      rintro _ rfl
      exact upper_atom.mpr fun _ i => by simp [e,equal,load,val,z,decision_read n i]
    have live : (· = l) ⊢ᶜ Upper (Atom (fun h => e h = some (.bool false))) := by
      rintro _ rfl
      exact upper_atom.mpr fun _ i => by simp [e,equal,load,val,z,decision_read p i]
    apply (loop_invariant_sum delayed (skip_spec _) (loop_done live Cmd.skip)).strengthen
    rintro _ rfl
    exact plus_iff.mpr ⟨f,l,Group.ext (fun _ => or_comm),rfl,rfl⟩
  have ready : Triple (reviews x y k) (onlyDecision x true) (Upper (Atom (releasable x y))) :=
    (only_decision x y k true).weaken fun _ m =>
      upper_atom.mpr fun h i => decision_releasable x y k true ((m h).mp i)
  apply exact_tail (direct_public_iff qr qd rd k old) _
    (plus_iff.mpr ⟨l,f,rfl,p,n⟩) (late.bind call)
  apply test.congr
  intro s start h i
  rw [← seq_assoc]
  exact (postpone_veto d ((onlyDecision_source true).program (fun _ => q))
    (veto_source.program (fun j => if j = 0 then q else r)) ready (veto_contract q r)
      start i).trans (congrArg (extend reset) (wait_after_audit d k start i))

end Settlement
end
end CSL.Cmd
