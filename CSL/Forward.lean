import CSL.Tickets
import CSL.FilterTests
import CSL.Relay

/-! A lexical forwarding client with three separately scoped libraries.
Only the filter gets the signal. The wait sees unit, and the submission
service sees the saved request. Neither receives the ledger pointer. -/
namespace CSL.Relay
noncomputable section
open HeapLang Gate Queue Receipt
variable {Loc I : Type} [InfiniteLoc Loc] {p j : Loc}
  {f q s : Var → Expr Loc}

/-- The filter receives its signal address and the current request. -/
def atFlag (filter : Var → Expr Loc) (p : Loc) : Comp Loc :=
  withParam (fun flag n => invoke filter [heap| (flag,n)]) (.loc p)

def forward (filter wait service : Var → Expr Loc) (p j : Loc) : Comp Loc :=
  withParam (fun ports n =>
    [heap| let: d := {invoke filter [heap| (Fst ports,n)]} in
      Free (Fst ports) ;; {invoke wait [heap| #()]} ;;
      let: out := {invoke service (var d)} in
        (Snd ports) <- (d,Snd out) ;; !(Snd ports)])
    (.pair (.loc p) (.loc j))

theorem forward_prog : Prog (forward f q s p j) := withParam_prog _ _

theorem atFlag_eval (f : Var → Expr Loc) (p : Loc) (v : Value Loc) (h : Heap Loc) :
    atFlag f p (v,h) = fromInput f (.pair (.loc p) v,h) := by
  change (Raw.call (fromInput f) (fromInput_prog f)
    (Raw.binary Value.pair (Raw.val (.loc p)) (Raw.val v))).run (v,h) = _
  rw [Raw.binary_val,Raw.call_val]

theorem forward_code (f q s : Var → Expr Loc) (p j : Loc) :
    forward f q s p j = atFlag f p ;; input fun v => CSL.free (.loc p) ;;
      (constVal .unit ;; fromInput q ;; constVal v ;; submit (fromInput s) j) := by
  funext ⟨n,h⟩
  let u : Value Loc := .pair (.loc p) (.loc j)
  change (Raw.letIn (Raw.call (fromInput f) (fromInput_prog f)
    (Raw.binary Value.pair (Raw.project true (Raw.val u)) (Raw.val n))) fun d =>
    Raw.letIn (Raw.release (Raw.project true (Raw.val u))) fun _ =>
    Raw.letIn (Raw.call (fromInput q) (fromInput_prog q) (Raw.val .unit)) fun _ =>
    Raw.letIn (Raw.call (fromInput s) (fromInput_prog s) (Raw.val d)) fun out =>
    Raw.letIn (Raw.store (Raw.project false (Raw.val u))
      (Raw.binary Value.pair (Raw.val d) (Raw.project false (Raw.val out)))) fun _ =>
    Raw.load (Raw.project false (Raw.val u))).run (n,h) = _
  simp only [u, Raw.project_pair, ↓reduceIte, Bool.false_eq_true, Raw.let_run, Raw.free_val]
  have saved (d : Value Loc) :
      constVal d ;; fromInput s ;; record j d = constVal d ;; submit (fromInput s) j := by
    rw [seq_assoc]
    funext x
    change (pure (d,x.2) >>= _) = (pure (d,x.2) >>= _)
    rw [pure_bind,pure_bind]; rfl
  change (atFlag f p ;; input fun d => CSL.free (.loc p) ;;
    ((constVal .unit ;; fromInput q) ;; (constVal d ;; fromInput s ;; record j d))) (n,h) = _
  simp only [saved]
  simp only [seq_assoc]

/-- A lexical wait may have a different return type, internal states and
divergent paths. Its client only observes fault, progress and heap effects. -/
theorem forward_eq {k : Comp Loc} (plan : Planner k)
    (wait : Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp))) :
    forward f q s p j = relay (atFlag f p) k (fromInput s) p j := by
  rw [unit_emp] at wait
  have old : Triple (AtRow (state start)) (waitFor k) (Upper (Atom fun _ => emp)) := by
    apply (plan.wait.eachOut (q := fun _ => emp) rfl).strengthen
    intro r z; rw [(atRow_iff ..).mp z]
    refine ⟨upper_atom.mpr ?_,lower_atRow.mpr rfl⟩
    rintro _ rfl; exact .inl rfl
  rw [forward_code]
  unfold relay process
  apply congrArg (seq _)
  apply congrArg input
  funext v
  rw [seq_assoc (CSL.free _), ← seq_assoc (constVal start) _ (submit _ _),
    ← seq_assoc (constVal start) _ (constVal v),
    (plan.waitProg.discard_iff start v).mp old,
    ((fromInput_prog q).discard_iff .unit v).mp wait]

/-- Cancel the deterministic prefix without dropping any of the payload. -/
theorem active_frame (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (old : Value Loc) (n : Nat) (Q : Ctx Loc) {payload : Heap Loc}
    (d : (received p j n old).2.disj payload) :
    Triple (AtRow (attach (received p j n old) payload)) (forward f q s p j) Q ↔
      Triple (AtRow (.unit,(Heap.cell j old).join payload))
        (fromInput q ;; constVal (request n) ;; submit (fromInput s) j) Q := by
  let x := attach (received p j n old) payload
  have on : flagged p true x.2 := Heap.join_owned (Heap.join_owned (Heap.get_cell _ _))
  have accepted : Triple (AtRow x) (atFlag f p) (AtRow x) :=
    Triple.point fun a z => (gate.eval x ⟨true,on⟩ a z).trans (and_iff_right on)
  have erase := (remove_signal ne n old).frame_row (.free _) d
  have start : Triple (AtRow (Value.unit,(Heap.cell j old).join payload)) (constVal .unit)
      (AtRow (Value.unit,(Heap.cell j old).join payload)) := Triple.const _ _
  rw [forward_code,accepted.bind_point_iff]
  have e : Triple (AtRow x) (CSL.free (.loc p) ;;
        (constVal .unit ;; fromInput q ;; constVal (request n) ;; submit (fromInput s) j)) Q ↔
      Triple (AtRow (.unit,(Heap.cell j old).join payload))
        (fromInput q ;; constVal (request n) ;; submit (fromInput s) j) Q := by
    rw [erase.bind_point_iff]
    simp only [seq_assoc]
    exact start.bind_point_iff
  refine ⟨fun t => e.mp ?_,fun t => Triple.dispatch (e.mpr t)⟩
  apply t.congr
  intro r z y hy
  have eq : y = x := (z y).mp hy
  subst y; rfl

/-- On an enabled input the deterministic prefix can be cancelled.
The remaining precondition is a single ledger. -/
theorem active_tail (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (old : Value Loc) (n : Nat) (Q : Ctx Loc) :
    Triple (AtRow (received p j n old)) (forward f q s p j) Q ↔
      Triple (AtRow (.unit,Heap.cell j old))
        (fromInput q ;; constVal (request n) ;; submit (fromInput s) j) Q := by
  simpa only [attach,Heap.join_emp] using
    active_frame (q := q) (s := s) ne gate old n Q (Heap.disj_emp _)

/-- Necessity already follows on one enabled input, without payload
or a lower bound for either decision. The reverse direction needs no
information about what value the wait returns. -/
theorem active_iff (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (service : Service (fromInput s)) (old : Value Loc) (n : Nat) :
    Triple (AtRow (received p j n old)) (forward f q s p j) (Upper (logged j n)) ↔
      Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp)) := by
  rw [active_tail ne gate,unit_emp]
  exact discard_before_atom_iff q (i := .unit) (fun _ => rfl)
    (service.submitProg j) (service.client j old n)

/-- Only the enabled destinations need ledger contracts. -/
theorem forward_from_logs [Nonempty I] (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (wait : Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp)))
    (a : Routes Loc I)
    (logs : ∀ i : Active a, Triple (AtRow (before j (a.old i.val) (a.dest i.val)))
      (submit (fromInput s) j) (logged j (a.dest i.val))) :
    Triple (inputs a p j) (forward f q s p j) (result a j) := by
  have program : Prog (submit (fromInput s) j) := by
    rw [← client_eq]; exact withParam_prog _ _
  rw [forward_code]
  rw [unit_emp] at wait
  apply ((gate.select _).strengthen (select_positive a)).bind
  apply Triple.weaken _ (output_union a j)
  apply Triple.sumOf
  intro i
  simp only [fun v => ((fromInput_prog q).discard_iff .unit v).mp wait]
  refine Triple.independent ?_
    (.input fun _ => .seq (.free _) (.seq (.constVal _) program))
    (tight_atom _) _
  apply Triple.dispatch
  exact (remove_signal ne _ _).bind ((Triple.const _ _).bind (logs i))

/-- The abstract client proof needs no reference planner or loop.
Discarding the admission result is justified before framing. -/
theorem forward_client [Nonempty I] (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (wait : Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp)))
    (service : Service (fromInput s)) (a : Routes Loc I) :
    Triple (inputs a p j) (forward f q s p j) (result a j) := by
  exact forward_from_logs ne gate wait a (fun _ => service.client j _ _)

/-- A single live request characterizes the exact scheduler contract
for this implementation of the ticket check. There is no condition on
the heaps of tickets that will remain parked. -/
theorem schedule_iff (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (service : Service (fromInput s)) (old : Value Loc) (n : Nat) :
    Triple (AtRow (received p j n old))
        (forward f (fun x => invoke redeem (q x)) s p j) (Upper (logged j n)) ↔
      Triple (UnitAtom emp) (fromInput q)
        (Selected (fun v _ => v = parked ∨ ∃ m, v = timer m)
          (fun v _ => v ≠ parked) (Upper (Atom fun _ => emp))) :=
  (active_iff ne gate service old n).trans redeem_iff

end
end CSL.Relay
