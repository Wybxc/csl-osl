import CSL.CommandAuditRouter

/-! An acceptance suite covering all requests on both routes can
still miss a failure to respond. Each service suppresses one kind
of answer. Their pooled decision log exhibits both kinds. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc}

def onlyDecision (x : Value Loc) (b : Bool) : Cmd Loc :=
  [cmd| {review x} ;; while: *x == #(Value.bool (!b)) do skip]

theorem onlyDecision_source (b : Bool) :
    Source (fun ι : Fin 1 → Loc => onlyDecision (.loc (ι 0)) b) :=
  .seq review_source (.loop (.equal (.load (.port 0)) (.lit (.bool (!b)))) .skip)

/-- There is no fault, and no normal return on the opposite decision. -/
theorem only_decision (x y : Value Loc) (k : Int) (b : Bool) :
    Triple (reviews x y k) (onlyDecision x b) (Atom (decision x y k b)) := by
  let A := fun v => Atom (decision x y k v)
  let e := [operand| *x == #(Value.bool (!b))]
  have wait : A (!b) ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))) := by
    intro s u
    exact upper_atom.mpr fun h m => by simp [e,equal,val,load_cell ((u h).mp m)]
  have done : A b ⊢ᶜ Upper (Atom (fun h => e h = some (.bool false))) := by
    intro s u
    exact upper_atom.mpr fun h m => by
      have read := load_cell ((u h).mp m)
      cases b <;> simp [e,equal,val,read]
  apply (review_spec x y k).bind
  apply (loop_invariant_sum wait (skip_spec _) (loop_done done Cmd.skip)).strengthen
  intro s u
  cases b
  · exact u
  · obtain ⟨v,w,rfl,yes,no⟩ := plus_iff.mp u
    exact plus_iff.mpr ⟨w,v,Group.ext (fun _ => or_comm),no,yes⟩

theorem only_log (q r d : Loc) (k : Int) (b : Bool) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    Triple (Resource (pt z (.bool b)) (reviews x y k))
      (auditedLog x y z (onlyDecision x b))
      (Resource (pt z (.bool b)) (recorded x)) := by
  intro x y z
  apply audited_fixed d _ b ((onlyDecision_source b).program (fun _ => q))
  apply (only_decision x y k b).weaken
  intro _ m
  apply upper_atom.mpr
  intro h i
  exact ⟨decision_releasable x y k b ((m h).mp i),load_cell ((m h).mp i)⟩

theorem split_router_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      let k := fun b => auditedLog x y z (onlyDecision x b)
      [cmd| if: *z then {k true} else {k false}]) :=
  .branch (.load (.port 2))
    (auditedLog_source (onlyDecision_source true) (fun _ => 0))
    (auditedLog_source (onlyDecision_source false) (fun _ => 0))

theorem split_reports_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      reportBy z (fun b => auditedLog x y z (onlyDecision x b))) :=
  audit_router_source (n := 1) (lib := fun b ι => onlyDecision (.loc (ι 0)) b)
    onlyDecision_source (fun _ _ => 0)

/-- Even a product at entry and a separate retry guarantee for
each decision are insufficient to certify each provider. -/
theorem pooled_gap (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let P := reviews x y k
    let start := Sep P (Atom (fun f => ∃ b, pt z (.bool b) f))
    let client := fun m => auditedLog x y z (onlyDecision x m)
    let plain := fun b => Resource (pt z (.bool b)) (recorded x)
    let label := fun m b => Resource (pt z (.pair (.bool m) (.bool b))) (recorded x)
    (∃ s, start s) ∧
      Triple start [cmd| if: *z then {client true} else {client false}]
        (Plus (plain true) (plain false)) ∧
      ¬ Triple start (reportBy z client) (SumOf fun m => Plus (label m true) (label m false)) := by
  intro x y z P start client plain label
  refine ⟨route_ready qr qd rd k,?_,?_⟩
  · let routed := [cmd| if: *z then {client true} else {client false}]
    have part (b) : Triple (Resource (pt z (.bool b)) P) routed (plain b) := by
      apply (only_log q r d k b).congr
      intro s p h i
      have read : load (val z) h = some (.bool b) := decision_read p i
      unfold routed
      rw [branch,read]
      cases b <;> rfl
    apply ((part true).plus (part false)).strengthen
    intro s m
    obtain ⟨u,rfl,t⟩ := selector_sum d Value.bool m
    refine plus_iff.mpr ⟨u true,u false,Group.ext ?_,t true,t false⟩
    intro h
    constructor
    · rintro ⟨b,i⟩
      cases b
      · exact .inr i
      · exact .inl i
    · rintro (i|i)
      · exact ⟨true,i⟩
      · exact ⟨false,i⟩
  · intro test
    have both := (reportBy_iff client d P (fun _ _ => recorded x)).mp test true
    obtain ⟨s,p⟩ := review_group qr qd rd k (.bool true)
    obtain ⟨_,_,l,t⟩ := (both.both (only_log q r d k true)).run (spread_sees s) p
    exact (marked_both l).1 t

end
end CSL.Cmd.Settlement
