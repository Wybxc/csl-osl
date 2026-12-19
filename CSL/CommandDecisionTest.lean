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

/-- A deployment that exhibits both marks also passes the previous
memory test. Use its own success to justify forgetting the mark. -/
private theorem pass_size {c : Cmd Loc}
    (test : Triple P (auditedLog (.loc q) (.loc r) (.loc d) c)
      (Plus (Resource (pt (.loc d) (.bool true)) (recorded (.loc q)))
        (Resource (pt (.loc d) (.bool false)) (recorded (.loc q))))) :
    Triple P (managedLog (.loc q) (.loc r) (.loc d) c) (Upper (Atom twoCells)) := by
  let z := Value.loc d
  let x := Value.loc q
  have reset (b : Bool) : Triple (Resource (pt z (.bool b)) (recorded x))
      [cmd| *z := #()] (Upper (Atom twoCells)) := by
    have t := reset_slot z (.bool b) .unit (recorded x)
    rw [recorded_with] at t
    exact t.weaken (evidence_two _ _)
  apply forget_decision test
  apply ((reset true).plus (reset false)).weaken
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
      Triple P (lib ι) (Plus (Upper (Atom yes)) (Upper (Atom no))) := by
  intro x y z yes no out
  have pc := src.program ι
  constructor
  · intro test
    have layout := managed_required qr src ι room (pass_size test)
    have used := (audited_prefix_iff d old pc layout).mp test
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
    exact (audited_prefix_iff d old pc layout).mpr
      ((open_status d old _).bind (frame check pc _))

end
end CSL.Cmd.Settlement
