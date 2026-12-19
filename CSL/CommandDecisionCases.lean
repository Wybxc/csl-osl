import CSL.CommandDecisionLog

/-! Two operationally different, memory-safe reviewers on an entire
group of tickets. The ordinary log erases the distinction. A log
whose last write records the decision can certify it. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {old : Value Loc}

theorem reject_claims (q d : Loc) :
    Triple (Upper (Atom (claims q d))) (rejectClaim (.loc q))
      (Upper (Atom (pt (.loc q) (.bool false)))) := by
  unfold claims
  apply upper_exists
  intro b
  exact (reject_at q b).strengthen
    (fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2)

/-- Both reviewers pass even the complete original observation,
before the policy is hidden and on every individual installed input. -/
theorem same_claim_log (r : Loc) {h : Heap Loc}
    (entry : hsep (claims q d) (pt (.loc d) old) h) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    managedLog x y z (matchLedger x y) h = managedLog x y z (rejectClaim x) h := by
  intro x y z
  exact managed_forgets (matchLedger_source.program (fun i => if i = 0 then q else r))
    (rejectClaim_source.program (fun _ => q)) (match_ledger q r d)
    ((reject_claims q d).weaken
      (fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i))) entry

theorem match_both (qr : q ≠ r) (rd : r ≠ d) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Atom (claims q d)) (matchLedger x y)
      (Plus (Upper (Atom (fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h)))
        (Upper (Atom (pt x (.bool false))))) := by
  intro x y
  let valid := hsep (pt x y) (pt y .unit)
  let other := fun h => ∃ b, b ≠ r ∧ hsep (pt x (.loc b)) (pt (.loc b) .unit) h
  have yes := (match_registered q r).weaken (Q' := Upper (Atom (fun h =>
      ∃ w, hsep (pt x (.bool true)) (pt y w) h)))
    (fun _ m => upper_atom.mpr fun _ i => ⟨.unit,upper_atom.mp m i⟩)
  have no : Triple (Upper (Atom other)) (matchLedger x y) (Upper (Atom (pt x (.bool false)))) := by
    unfold other
    apply upper_exists
    intro b
    by_cases e : b = r
    · rintro _ ⟨s,_,m⟩
      obtain ⟨_,i⟩ := s.live
      exact ((upper_atom.mp m i).1 e).elim
    exact (match_other q e).strengthen
      (fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2)
  apply (yes.plus no).strengthen
  intro s m
  apply plus_upper_iff.mpr
  refine ⟨upper_atom.mpr ?_,?_,?_⟩
  · intro h i
    obtain ⟨b,_,u⟩ := (m h).mp i
    by_cases e : b = r
    · subst b; exact .inl u
    · exact .inr ⟨b,e,u⟩
  · have hit : valid ((Heap.cell q y).join (Heap.cell r .unit)) :=
      ⟨_,_,cell_disjoint qr _ _,rfl,by simp [x],by simp [y]⟩
    exact lower_upper_atom.mpr ⟨_,(m _).mpr ⟨r,rd,hit⟩,hit⟩
  · obtain ⟨b,away⟩ := InfiniteLoc.fresh [q,r,d]
    have distinct : b ≠ q ∧ b ≠ r ∧ b ≠ d := by simpa using away
    have ticket : hsep (pt x (.loc b)) (pt (.loc b) .unit)
        ((Heap.cell q (.loc b)).join (Heap.cell b .unit)) :=
      ⟨_,_,cell_disjoint distinct.1.symm _ _,rfl,by simp [x],by simp⟩
    exact lower_upper_atom.mpr ⟨_,(m _).mpr ⟨b,distinct.2.2,ticket⟩,b,distinct.2.1,ticket⟩

theorem audited_claims_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      auditedLog x y (.loc (ι 2)) (matchLedger x y)) :=
  auditedLog_source matchLedger_source (fun i => if i = 0 then 0 else 1)

theorem audited_reject_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      auditedLog x (.loc (ι 1)) (.loc (ι 2)) (rejectClaim x)) :=
  auditedLog_source rejectClaim_source (fun _ => 0)

/-- For the complete group, both decision marks are required. The
always-rejecting implementation satisfies its own log guarantee, but
can no longer replace the matching implementation. -/
theorem audit_separates (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let input := Resource (pt z old) (Atom (claims q d))
    let out := fun b => Resource (pt z (.bool b)) (recorded x)
    let both := Plus (out true) (out false)
    Triple input (auditedLog x y z (matchLedger x y)) both ∧
      Triple input (auditedLog x y z (rejectClaim x)) (out false) ∧
      ¬ Triple input (auditedLog x y z (rejectClaim x)) both := by
  intro x y z input out both
  have narrow : Atom (claims q d) ⊢ᶜ Upper (Atom (claims q d)) :=
    fun s m => ⟨s,Group.incl_refl _,m⟩
  have no := (reject_claims q d).strengthen narrow
  have always : Triple input (auditedLog x y z (rejectClaim x)) (out false) := by
    apply (open_status d old _).bind
    apply (frame no (rejectClaim_source.program (fun _ => q)) _).bind
    apply keep_decision
    · exact fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i)
    · exact fun _ m => upper_atom.mpr fun _ i => load_one (upper_atom.mp m i)
  refine ⟨?_,always,?_⟩
  · have pc := matchLedger_source.program (fun i => if i = 0 then q else r)
    have call := (match_ledger q r d).strengthen narrow
    exact (audited_prefix_iff d old pc call).mpr
      ((open_status d old _).bind (frame (match_both qr rd) pc _))
  intro ok
  obtain ⟨s,p⟩ := (logged_claim_ready q d old).mpr qd
  obtain ⟨_,_,l,w⟩ := (ok.both always).run (spread_sees _) p
  exact (marked_both l).2 w


/-- The pending contribution is silent. A reviewer with the usual
whole-group contract, direct or staged, still gives both decision
logs. No separate contract is used for the pending ticket. -/
theorem audit_review (d : Loc) (old : Value Loc) {k : Int} {c : Cmd Loc}
    (made : Program c)
    (check : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    Triple (Resource (pt z old) (reviews x y k)) (auditedLog x y z c)
      (Plus (Resource (pt z (.bool true)) (recorded x))
        (Resource (pt z (.bool false)) (recorded x))) := by
  intro x y z
  let A (b : Bool) := Atom (decision x y k b)
  let B (b : Bool) := Resource (pt z (.bool b)) (recorded x)
  have boolSum (D : Bool → HCtx Loc) : Plus (D true) (D false) = SumOf D := by
    unfold Plus
    congr 1
    funext b
    cases b <;> rfl
  have test : Triple (reviews x y k) c (SumOf A) := by rwa [← boolSum A]
  rw [show Plus (B true) (B false) = _ from boolSum B]
  apply audited_cases d old made test id
  · intro i s m
    exact upper_atom.mpr fun h j => decision_releasable x y k i ((m h).mp j)
  intro i s m
  exact upper_atom.mpr fun h j => load_cell ((m h).mp j)

/-- The input exists and both implementations meet the same marked
contract. In particular this example does not exploit an empty domain. -/
theorem audit_waiting (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (k : Int) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let start := Resource (pt z old) (reviews x y k)
    let both := Plus (Resource (pt z (.bool true)) (recorded x))
        (Resource (pt z (.bool false)) (recorded x))
    (∃ s, start s) ∧
      Triple start (auditedLog x y z (review x)) both ∧
      Triple start (auditedLog x y z (stagedReview x)) both := by
  intro x y z start both
  exact ⟨review_group qr qd rd k old,
    audit_review d old (review_source.program (fun _ => q)) (review_spec x y k),
    audit_review d old (stagedReview_source.program (fun _ => q)) (stagedReview_spec q y k)⟩

end
end CSL.Cmd.Settlement
