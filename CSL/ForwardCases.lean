import CSL.Forward
import CSL.RelayCases
import CSL.Retry

/-! Two public implementations of the entire forwarding path.
The admitted request carries two possible payloads. Its disabled peer
has no ledger, and may even name a different destination. -/
namespace CSL.Relay
noncomputable section
open HeapLang Gate Queue Receipt
variable {Loc : Type} [InfiniteLoc Loc] {p j d : Loc}

def inspect (z : Var) : Expr Loc :=
  [heap| if: !(Fst z) then Snd z else {diverge}]

def pollFlag (z : Var) : Expr Loc :=
  [heap| (while: (if: !(Fst z) then #false else #true) do #()) ;; Snd z]

theorem inspect_code (p : Loc) : atFlag inspect p = check p := by
  funext ⟨v,h⟩
  rw [atFlag_eval]
  let z : Value Loc := .pair (.loc p) v
  change (Raw.ifThenElse (Raw.load (Raw.project true (Raw.val z)))
    (Raw.project false (Raw.val z)) Raw.diverge).run (z,h) = _
  simp only [z,Raw.project_pair,Bool.false_eq_true,↓reduceIte]
  exact Raw.Expr.closed _ _ _ _

theorem pollFlag_code (p : Loc) : atFlag pollFlag p = spin p := by
  funext ⟨v,h⟩
  rw [atFlag_eval]
  let z : Value Loc := .pair (.loc p) v
  change (Raw.letIn (Raw.whileDo (Raw.ifThenElse (Raw.load (Raw.project true (Raw.val z)))
    (Raw.val (.bool false)) (Raw.val (.bool true))) (Raw.val .unit)) fun _ =>
      Raw.project false (Raw.val z)).run (z,h) = _
  simp only [z,Raw.project_pair,Bool.false_eq_true,↓reduceIte]
  exact Raw.Expr.closed _ _ _ _

def tickets (_ : Var) : Expr Loc :=
  choose [heap| #false] (choices fun n : Nat => [heap| #n])

theorem tickets_code : fromInput tickets = congested (Loc := Loc) := by
  funext x a z; apply propext; apply exists_congr; intro b; cases b <;> rfl

theorem tickets_ok :
    Triple (UnitAtom emp) (fromInput (fun x => invoke redeem (tickets x)))
      (Upper (Atom (Loc := Loc) fun _ => emp)) := by
  change Triple _ (fromInput tickets ;; fromInput redeem) _
  rw [tickets_code]
  exact congested_ok.redeem

theorem admission_ok :
    Triple (UnitAtom emp) (fromInput (fun _ => awaitReply (retry true)))
      (Upper (Atom (Loc := Loc) fun _ => emp)) := by
  rw [unit_emp]
  exact retry_wait.eachOut rfl

/-- A nondeterministic schedule, a heap clock, and a buffered service
realize exactly the original collecting arrow for every input. -/
theorem buffered_forward (p j : Loc) :
    forward pollFlag (fun x => invoke redeem (tickets x))
      (fun _ => choose (choices fun n => issue n true) (choices fun n => issue n false)) p j =
      relay (spin p) congested buffered p j := by
  rw [forward_eq congested_ok tickets_ok,pollFlag_code,buffered_code]

/-- An address-reuse retry loop replaces the entire clock. -/
theorem direct_forward (p j : Loc) :
    forward inspect (fun _ => awaitReply (retry true))
      (fun _ => choose [heap| (#0,#true)] [heap| (#0,#false)]) p j =
      relay (check p) instant direct p j := by
  rw [forward_eq instant_ok admission_ok,inspect_code,direct_code]

theorem buffered_outputs (ne : p ≠ j) (n m : Nat) :
    Triple (inputs (lanes d n m) p j)
      (forward pollFlag (fun x => invoke redeem (tickets x))
        (fun _ => choose (choices fun r => issue r true) (choices fun r => issue r false)) p j)
      (Atom (fun v h => ∃ b t, (v,h) = attach (after j n b) (marker d t))) := by
  rw [buffered_forward]
  exact first_stack ne n m

theorem direct_outputs (ne : p ≠ j) (n m : Nat) :
    Triple (inputs (lanes d n m) p j)
      (forward inspect (fun _ => awaitReply (retry true))
        (fun _ => choose [heap| (#0,#true)] [heap| (#0,#false)]) p j)
      (Atom (fun v h => ∃ b t, (v,h) = attach (after j n b) (marker d t))) := by
  rw [direct_forward]
  exact replacement_stack ne n m

theorem buffered_coverage (ne : p ≠ j) (hp : d ≠ p) (hj : d ≠ j) (n m : Nat) :
    Triple (inputs (lanes d n m) p j)
      (forward pollFlag (fun x => invoke redeem (tickets x))
        (fun _ => choose (choices fun r => issue r true) (choices fun r => issue r false)) p j)
      (serves (lanes d n m)) ↔ n = m := by
  rw [buffered_forward]
  exact live_destinations ne hp hj n m

/-- Every one-call triple of the retry primitive is preserved (retry_same).
The corresponding replacement inside the waiting loop fails even on
the single enabled request, before any payload needs to be framed. -/
theorem retry_replacement_fails {f s : Var → Expr Loc} (ne : p ≠ j)
    (gate : Filter p (atFlag f p)) (old : Value Loc) (n : Nat) (Q : Ctx Loc) :
    ¬ Triple (AtRow (received p j n old))
        (forward f (fun _ => awaitReply (retry false)) s p j) Q := by
  rw [active_tail ne gate]
  intro t
  obtain ⟨a,silent⟩ := retry_stalls (Loc := Loc)
  obtain ⟨b,no⟩ := silent_with_cell (fun _ => awaitReply (retry false))
    (i := .unit) (a := a) (fun _ => rfl) j old silent
  obtain ⟨y,h⟩ := t.reach.reach.progress (x := (.unit,Heap.cell j old)) b (fun _ => Iff.rfl)
  exact no _ h

/-- The second path allocates a cell and parks permanently. -/
def unclaimed (_ : Var) : Expr Loc :=
  choose [heap| #0] [heap| ref #() ;; #false]

private theorem unclaimed_code :
    fromInput unclaimed = either (constVal (timer (Loc := Loc) 0))
      (alloc .unit ;; constVal parked) := by
  funext x a z; apply propext; apply exists_congr; intro b
  cases b
  · change ((Raw.ref (Raw.val .unit)).run ;; constVal parked) x a z ↔ _
    rw [Raw.ref_val]; rfl
  · rfl

/-- The wait is valid and thus replaceable in the full client. A cell
retained on a path that has no outcome is invisible to the caller. -/
theorem unclaimed_ok :
    Triple (UnitAtom emp)
      (fromInput (fun x => invoke redeem (unclaimed x)))
      (Upper (Atom (Loc := Loc) fun _ => emp)) := by
  change Triple _ (fromInput unclaimed ;; fromInput redeem) _
  rw [unclaimed_code,unit_emp,redeem_iff]
  have park : Triple (AtRow (state start)) (alloc (Value.unit (Loc := Loc)) ;; constVal parked)
      (Upper (Atom fun v _ => v = parked)) := by
    apply (Triple.alloc _ _).bind
    apply Triple.rows
    exact fun x _ => (Triple.const x _).eachOut rfl
  apply ((Triple.const _ _).either park).weaken
  intro r h
  obtain ⟨s,t,rfl,u,v⟩ := plus_iff.mp h
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ?_,?_⟩
  · rintro y (hy|hy)
    · exact .inr ⟨0,congrArg Prod.fst ((u y).mp hy)⟩
    · exact .inl (upper_atom.mp v hy)
  · exact ⟨state (timer 0),.inl ((u _).mpr rfl),by
      change timer (Loc := Loc) 0 ≠ parked; simp [timer,parked]⟩
  · intro a ha
    apply upper_atom.mpr
    intro y hy
    rcases (ha y).mp hy with ⟨h|h,e⟩
    · exact congrArg Prod.snd ((u y).mp h)
    · exact (e (upper_atom.mp v h)).elim

theorem unclaimed_not_planner : ¬ Planner (fromInput (unclaimed (Loc := Loc))) := by
  intro b
  have t := b.schedule
  rw [unclaimed_code] at t
  obtain ⟨s,h,u,_⟩ := t.test .allFree _ (fun _ => Iff.rfl)
  obtain ⟨p,free⟩ := Heap.fresh (Heap.emp (Loc := Loc))
  have hit : s.has (parked,Heap.cell p .unit) :=
    (h.mem _).mp ((either_eval ..).mpr (.inr (seq_normal.mpr
      ⟨_,⟨p,free,rfl⟩,rfl⟩)))
  have impossible : Heap.cell p .unit = Heap.emp := by
    rcases upper_atom.mp u hit with e|⟨n,e⟩ <;> exact congrArg Prod.snd e
  have e := Heap.get_cell p Value.unit
  rw [impossible,free] at e
  contradiction

/-- Both decisions and the correct ledger are compatible with a leak.
Checking just these facts misses an extra cell at *every* normal exit. -/
theorem extra_cell {f s : Var → Expr Loc} (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (service : Service (fromInput s)) (old : Value Loc) (n : Nat) :
    Triple (AtRow (received p j n old)) (forward f (fun _ => [heap| ref #()]) s p j)
        (Resource (fun h => ∃ a, pt a .unit h) (logged j n)) ∧
    ¬ Triple (AtRow (received p j n old)) (forward f (fun _ => [heap| ref #()]) s p j)
        (Upper (logged j n)) := by
  have code : fromInput (fun _ => [heap| ref #()]) = alloc (Value.unit (Loc := Loc)) := by
    funext x
    change (Raw.ref (Raw.val Value.unit)).run x = _
    rw [Raw.ref_val]
  rw [active_tail ne gate,active_iff ne gate service,code,unit_emp]
  constructor
  · let h := Heap.cell j old
    let F : HProp Loc := fun l => ∃ a, pt a .unit l
    have get : Triple (AtRow (Value.unit,Heap.emp)) (alloc .unit ;; constVal (request n))
        (Upper (Atom (fun v l => v = request n ∧ F l))) := by
      apply (Triple.alloc _ _).bind
      apply Triple.rows
      exact fun y hy => (Triple.const _ _).eachOut ⟨rfl,_,hy⟩
    apply Triple.bind _ ((service.client j old n).frame (service.submitProg j) F)
    apply ((get.frame (.seq (.alloc _) (.constVal _)) (· = h)).strengthen
      (attach_empty .unit h)).weaken
    rw [resource_upper_atom,← upper_atRow,AtRow,resource_upper_atom]
    intro r b
    apply upper_atom.mpr
    intro x hx
    obtain ⟨l,m,d,e,⟨v,u⟩,rfl⟩ := upper_atom.mp b hx
    exact ⟨h,l,d.symm,e.trans (Heap.join_comm d),Prod.ext v rfl,u⟩
  · intro t
    obtain ⟨u,h,g⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    obtain ⟨a,fresh⟩ := Heap.fresh (Heap.emp (Loc := Loc))
    have m := (h.mem (.loc a,Heap.cell a .unit)).mp ⟨a,fresh,rfl⟩
    have empty : Heap.cell a .unit = Heap.emp := upper_atom.mp g m
    have e := Heap.get_cell a Value.unit
    rw [empty,fresh] at e
    contradiction

end
end CSL.Relay
