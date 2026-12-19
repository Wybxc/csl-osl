import CSL.CommandDecisionLog

/-! Observing genuine approvals and refusals in the managed client.
The converse uses the two directions of coverage of an installed
group. It does not assign a fresh policy at the reviewer cut. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {q r d : Loc} {old : Value Loc}
  {P : HCtx Loc} {lib : (Fin n → Loc) → Cmd Loc}

private theorem read_back {s : Embedding Loc} {g : Heap Loc} {b : Bool}
    (fix : s.loc q = q) (bit : (s.heap g).get q = some (.bool b)) :
    g.get q = some (.bool b) := by
  have e := s.get g q
  rw [fix,bit] at e
  cases w : g.get q with
  | none => simp [w] at e
  | some v =>
    rw [w,Option.map_some] at e
    exact congrArg some ((s.value_eq v (.bool b)).mp (Option.some.inj e).symm)

/-- No address or value of the remaining cell needs to be known. -/
theorem recorded_one (x : Value Loc) :
    recorded x ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h)) := by
  intro u m
  apply upper_atom.mpr
  intro h i
  rcases upper_atom.mp m.1 i with j|⟨_,j⟩ <;> exact ⟨_,_,j⟩

private theorem reset_size {B : HCtx Loc}
    (one : B ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h))) (d : Loc) (b : Bool) :
    let z := Value.loc d
    Triple (Resource (pt z (.bool b)) B) [cmd| *z := #()] (Upper (Atom twoCells)) := by
  intro z
  apply (reset_slot z (.bool b) .unit B).weaken
  rintro _ ⟨_,m,cover,_⟩
  apply upper_atom.mpr
  intro h i
  obtain ⟨l,f,cut,e,j,n⟩ := cover h i
  obtain ⟨p,w,c⟩ := upper_atom.mp (one m) j
  exact ⟨p,w,z,.unit,l,f,cut,e,c,n⟩

/-- Erasing the mark preserves the two-cell test. -/
private theorem pass_size {c : Cmd Loc} {B : HCtx Loc}
    (one : B ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h)))
    (test : Triple P (auditedLog (.loc q) (.loc r) (.loc d) c)
      (Plus (Resource (pt (.loc d) (.bool true)) B)
        (Resource (pt (.loc d) (.bool false)) B))) :
    Triple P (managedLog (.loc q) (.loc r) (.loc d) c) (Upper (Atom twoCells)) := by
  apply forget_decision test
  apply ((reset_size one d true).plus (reset_size one d false)).weaken
  intro u m
  exact upper_atom.mpr fun _ j => (upper_atom.mp (plus_upper_iff.mp m).1 j).elim id id

/-- Recover actual decision values. The ledger can carry an arbitrary
payload. Only the Boolean at q has to be readable through a placement. -/
private theorem recover_marks (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (prefixTest : Triple (Resource (pt (.loc d) old) P)
      ([cmd| *#(Value.loc d) := alloc(#())] ;; lib ι)
      (Resource (statusSlot d)
        (Plus (Upper (Atom (fun h => ∃ w, hsep (pt (.loc q) (.bool true)) (pt (.loc r) w) h)))
          (Upper (Atom (pt (.loc q) (.bool false))))))) :
    Triple P (lib ι) (Plus (Upper (Atom (fun h => h.get q = some (.bool true))))
      (Upper (Atom (fun h => h.get q = some (.bool false))))) := by
  have hidden : P ⊢ᶜ Upper (Atom (fun h => ¬ Reachable ι h d)) := by
    intro s p
    apply upper_atom.mpr
    intro h i
    obtain ⟨_,_,_,ports,dx,bound⟩ := upper_atom.mp (room p) i
    exact root_unreachable ports dx bound
  rw [resource_plus,resource_upper_atom,resource_upper_atom] at prefixTest
  have installed := src.test_supplied ι hidden prefixTest
  apply src.recover_plus ι _ installed
  intro u p h i
  obtain ⟨xs,qx,_,ports,dx,input⟩ := upper_atom.mp (room p) i
  obtain ⟨f,adm,cut,s,fix,place,_⟩ := place_status old dx input
  refine ⟨f,adm,cut,s,funext (fun j => fix _ (ports j)),place,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨l,b,_,e,⟨_,t⟩,_⟩
    apply read_back (fix _ qx)
    rw [e]
    exact Heap.join_owned (show l.get q = some (.bool true) from load_cell t)
  · rintro ⟨l,b,_,e,t,_⟩
    apply read_back (fix _ qx)
    rw [e]
    exact Heap.join_owned (show l.get q = some (.bool false) from load_one t)

/-- Exact acceptance contract for the marked client. No assumption
of individual termination, two branches per input, or independence
between a mark and a retry is required. -/
theorem audit_both_for {B : HCtx Loc} (accept : recorded (.loc q) ⊢ᶜ B)
    (one : B ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h)))
    (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h))) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let yes := fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h
    let no := pt x (.bool false)
    let out := fun b => Resource (pt z (.bool b)) B
    Triple (Resource (pt z old) P) (auditedLog x y z (lib ι)) (Plus (out true) (out false)) ↔
      Triple P (lib ι) (Plus (Upper (Atom yes)) (Upper (Atom no))) := by
  intro x y z yes no out
  have pc := src.program ι
  constructor
  · intro test
    have layout := managed_required qr src ι room (pass_size one test)
    have used := (audit_prefix_for accept d old pc layout).mp test
    have marks := recover_marks src ι room used
    apply (layout.both marks).weaken
    rintro u ⟨shape,bits⟩
    obtain ⟨_,l,rhit⟩ := plus_upper_iff.mp bits
    apply plus_upper_iff.mpr
    refine ⟨upper_atom.mpr (fun _ i => (upper_atom.mp shape i).symm),?_,?_⟩
    · obtain ⟨h,i,b⟩ := lower_upper_atom.mp l
      refine lower_upper_atom.mpr ⟨h,i,(upper_atom.mp shape i).resolve_left ?_⟩
      intro neg
      cases Option.some.inj (b.symm.trans (show h.get q = some (.bool false) from load_one neg))
    · obtain ⟨h,i,b⟩ := lower_upper_atom.mp rhit
      refine lower_upper_atom.mpr ⟨h,i,(upper_atom.mp shape i).resolve_right ?_⟩
      rintro ⟨_,pos⟩
      cases Option.some.inj (b.symm.trans (show h.get q = some (.bool true) from load_cell pos))
  · intro check
    have layout : Triple P (lib ι) (Upper (Atom (releasable x y))) := by
      apply Triple.weaken check
      intro u m
      exact upper_atom.mpr fun _ i => (upper_atom.mp (plus_upper_iff.mp m).1 i).symm
    exact (audit_prefix_for accept d old pc layout).mpr
      ((open_status d old _).bind (frame check pc _))


theorem audited_iff (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h))) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let yes := fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h
    let no := pt x (.bool false)
    let out := fun b => Resource (pt z (.bool b)) (recorded x)
    Triple (Resource (pt z old) P) (auditedLog x y z (lib ι)) (Plus (out true) (out false)) ↔
      Triple P (lib ι) (Plus (Upper (Atom yes)) (Upper (Atom no))) :=
  audit_both_for (fun _ m => m) (recorded_one _) qr src ι room old

/-- A single class of requests can prescribe a decision. The input
can be a joint assertion, not necessarily a singleton or an upper
bound. The forward use of the contract needs no privacy premise. -/
theorem audited_fixed (d : Loc) (old : Value Loc) (b : Bool) {c : Cmd Loc}
    (made : Program c)
    (check : Triple P c (Upper (Atom (fun h =>
      releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool b))))) :
    Triple (Resource (pt (.loc d) old) P) (auditedLog (.loc q) (.loc r) (.loc d) c)
      (Resource (pt (.loc d) (.bool b)) (recorded (.loc q))) := by
  apply (open_status d old _).bind
  apply (frame check made _).bind
  apply keep_decision
  · exact fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).1
  · exact fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2

/-- No actual decision of the opposite kind can be hidden by the
log. On the covered footprint the suffix must return, for each
particular allocator that brought execution there. -/
private theorem required_bit {B : HCtx Loc} {b : Bool} {c : Cmd Loc}
    (cover : Triple P c (Upper (Atom (hsep (releasable (.loc q) (.loc r)) (statusSlot d)))))
    (whole : Triple P (c ;; keepDecision (.loc q) (.loc r) (.loc d))
      (Resource (pt (.loc d) (.bool b)) B)) :
    Triple P c (Upper (Atom (fun g => g.get q = some (.bool b)))) := by
  let A := fun g => hsep (releasable (.loc q) (.loc r)) (statusSlot d) g
  have reflect : Triple P c (Upper (Atom (fun g => A g → g.get q = some (.bool b)))) := by
    apply before_upper whole
    rintro u mark a _ _ live ⟨g,f,cut,rfl,layout,slot⟩
    have flag : ∃ v, g.get q = some (.bool v) := by
      rcases layout with no|⟨_,yes⟩
      · exact ⟨false,load_one no⟩
      · exact ⟨true,load_cell yes⟩
    obtain ⟨v,e⟩ := flag
    let G := fun h => releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool v)
    have keep := keep_decision d v (q := q) (r := r) (Q := Upper (Atom G))
      (fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).1)
      (fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2)
    rw [resource_upper_atom] at keep
    obtain ⟨s,exits,seen⟩ := keep.test a (g.join f)
      (upper_atom.mpr (by rintro _ rfl; exact ⟨g,f,cut,rfl,⟨layout,e⟩,slot⟩))
    obtain ⟨h,i⟩ := s.live
    have eq := (decision_read seen i).symm.trans (decision_read mark (live h ((exits.mem h).mpr i)))
    exact (Heap.join_owned (f := f) e).trans eq
  apply (cover.both reflect).weaken
  exact fun _ m => upper_atom.mpr fun _ i => upper_atom.mp m.2 i (upper_atom.mp m.1 i)

/-- The exact business contract for a single expected decision.
As for the dual test, progress belongs to the entire input class. -/
theorem audit_fixed_for {B : HCtx Loc} (accept : recorded (.loc q) ⊢ᶜ B)
    (one : B ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h)))
    (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (old : Value Loc) (b : Bool) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    Triple (Resource (pt z old) P) (auditedLog x y z (lib ι))
      (Resource (pt z (.bool b)) B) ↔
      Triple P (lib ι) (Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))) := by
  intro x y z
  refine ⟨fun test => ?_,fun check =>
    (audited_fixed d old b (src.program ι) check).weaken (resource_mono accept)⟩
  have layout := managed_required qr src ι room (forget_decision test (reset_size one d b))
  have cover := (open_status d old _).bind (frame layout (src.program ι) (statusSlot d))
  rw [resource_upper_atom] at cover
  unfold auditedLog at test
  rw [← seq_assoc] at test
  have hidden : P ⊢ᶜ Upper (Atom (fun h => ¬ Reachable ι h d)) := by
    intro s p
    apply upper_atom.mpr
    intro h i
    obtain ⟨_,_,_,ports,dx,bound⟩ := upper_atom.mp (room p) i
    exact root_unreachable ports dx bound
  have installed := src.test_supplied ι hidden (required_bit cover test)
  have flag : Triple P (lib ι) (Upper (Atom (fun g => g.get q = some (.bool b)))) := by
    apply src.recover_upper ι _ installed
    intro u p h i
    obtain ⟨xs,qx,_,ports,dx,input⟩ := upper_atom.mp (room p) i
    obtain ⟨f,adm,cut,s,fix,place,_⟩ := place_status old dx input
    exact ⟨f,adm,cut,s,funext (fun j => fix _ (ports j)),place,fun _ => read_back (fix _ qx)⟩
  apply (layout.both flag).weaken
  exact fun _ m => upper_atom.mpr fun _ i => ⟨upper_atom.mp m.1 i,upper_atom.mp m.2 i⟩


theorem audited_fixed_iff (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (old : Value Loc) (b : Bool) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    Triple (Resource (pt z old) P) (auditedLog x y z (lib ι))
      (Resource (pt z (.bool b)) (recorded x)) ↔
      Triple P (lib ι) (Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))) :=
  audit_fixed_for (fun _ m => m) (recorded_one _) qr src ι room old b

end
end CSL.Cmd.Settlement
