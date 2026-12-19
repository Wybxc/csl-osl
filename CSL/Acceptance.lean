import CSL.Decision
import CSL.Blind
import CSL.Deterministic
import CSL.Signal

/-! A weak end-to-end test and the exact forwarding specification
require precisely the same two library contracts. The gate is fixed.
No tests prescribe the first component of the service's reply. -/
namespace CSL.Relay
noncomputable section
open HeapLang Gate Receipt
variable {Loc I : Type} [InfiniteLoc Loc] {p j : Loc}
  {f q s : Var → Expr Loc} {P Q : Ctx Loc}

/-- The actual source prefix before the discarded call. -/
def accept (f : Var → Expr Loc) (p : Loc) : Comp Loc :=
  withParam (fun flag n =>
    [heap| let: d := {invoke f [heap| (flag,n)]} in Free flag ;; d]) (.loc p)

theorem accept_code (f : Var → Expr Loc) (p : Loc) :
    accept f p = atFlag f p ;; input fun v => CSL.free (.loc p) ;; constVal v := by
  funext ⟨i,h⟩
  change (Raw.letIn (Raw.call (fromInput f) (fromInput_prog f)
    (Raw.binary Value.pair (Raw.val (.loc p)) (Raw.val i))) fun d =>
      Raw.letIn (Raw.release (Raw.val (.loc p))) fun _ => Raw.val d).run (i,h) = _
  simp only [Raw.let_run,Raw.free_val]; rfl

theorem no_wait (f s : Var → Expr Loc) (p j : Loc) :
    forward f (fun _ => unit) s p j = accept f p ;; submit (fromInput s) j := by
  have dummy : Triple (AtRow (Value.unit,Heap.emp)) (fromInput (fun _ => unit))
      (Upper (Atom (Loc := Loc) fun _ => emp)) := (Triple.const _ .unit).eachOut rfl
  rw [forward_code,accept_code,seq_assoc]
  simp only [fun v => ((fromInput_prog (fun _ => unit)).discard_iff .unit v).mp dummy]
  apply congrArg (seq _)
  funext x
  change _ = ((CSL.free (.loc p) ;; constVal x.1) ;; submit (fromInput s) j) x
  rw [seq_assoc]; rfl

theorem accept_exit (gate : Filter p (atFlag f p)) (x : Row Loc) (d : installed p x.2)
    (a : Allocator Loc) (y : Row Loc) :
    accept f p x a (some y) ↔ flagged p true x.2 ∧ y = (x.1,x.2.put p none) := by
  rw [accept_code,seq_normal]
  have next (e : flagged p true x.2) :
      (CSL.free (.loc p) ;; constVal x.1) x a (some y) ↔ y = (x.1,x.2.put p none) := by
    have hit (z) : CSL.free (.loc p) x a z ↔ z = some (.unit,x.2.put p none) :=
      access_hit e _ _ _ _
    rw [seq_single _ hit]
    exact (Option.some.injEq ..).to_iff
  constructor
  · rintro ⟨v,m,u⟩
    obtain ⟨on,e⟩ := (gate.eval x d _ _).mp m
    cases Option.some.inj e
    exact ⟨on,(next on).mp u⟩
  · rintro ⟨on,e⟩
    exact ⟨x,(gate.eval x d _ _).mpr ⟨on,rfl⟩,(next on).mpr e⟩

variable [Nonempty I]

private theorem accepted (gate : Filter p (atFlag f p)) (a : Routes Loc I)
    (admissible : P ⊢ᶜ inputs a p j) :
    Reach P (accept f p) ⊢ᶜ Resource (fun h => h.get p = none)
      (Atom fun v h => (∃ i : Active a, v = request (a.dest i.val)) ∧ emp h) := by
  rintro r ⟨X,⟨u,hx,hp⟩,mid⟩
  obtain ⟨dom,hit,selected⟩ := select_positive a (admissible hp)
  obtain ⟨_,cut,⟨v,rfl,pos⟩,_⟩ := cond_hit selected hit
  have key (i : Active a) (x) (m : (v i).has x) : x.1 = request (a.dest i.val) := by
    obtain ⟨_,_,_,eq,z,_⟩ := pos i
    rw [eq] at m
    obtain ⟨w,l,t,_,rfl⟩ := m
    have e : w = received p j (a.dest i.val) (a.old i.val) := (z _).mp t
    subst w; rfl
  apply resource_values.mpr
  constructor
  · intro y m
    obtain ⟨b,x,l,out⟩ := (exit_iff mid _).mp m
    have start := seen hx l
    obtain ⟨on,rfl⟩ := (accept_exit gate x (upper_atom.mp dom start) b y).mp out
    obtain ⟨i,t⟩ := (cut x).mpr ⟨start,on⟩
    exact ⟨⟨i,key i x t⟩,Heap.get_put ..⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨x,t⟩ := (v i).live
    obtain ⟨start,on⟩ := (cut x).mp ⟨i,t⟩
    obtain ⟨b,m⟩ := origin hx start
    refine ⟨x.2.put p none,(exit_iff mid _).mpr ⟨b,x,m,?_⟩⟩
    exact (accept_exit gate x (upper_atom.mp dom start) _ _).mpr
      ⟨on,Prod.ext (key i x t).symm rfl⟩

/-- The acceptance test fixes the entire set of visible entries and
requires the released signal address to be vacant in every output. -/
def entries (a : Routes Loc I) (p : Loc) : Ctx Loc :=
  Resource (fun h => h.get p = none)
    (Atom fun z g => (∃ i : Active a, ∃ b, z = entry (a.dest i.val) b) ∧ emp g)

/-- The server test only checks the set of visible entries and a single
vacancy. In particular, it need not inspect the ledger or any payload. -/
theorem visible_entries (ne : p ≠ j) (a : Routes Loc I) (sat : ∃ r, inputs a p j r) :
    result a j ⊢ᶜ entries a p := by
  intro r u
  apply resource_values.mpr
  constructor
  · intro x m
    obtain ⟨i,b,l,_,e⟩ := (u x).mp m
    exact ⟨⟨i,b,congrArg Prod.fst e⟩,upper_atom.mp (result_clear ne a sat u) m⟩
  · rintro _ ⟨i,b,rfl⟩
    obtain ⟨l,m⟩ := (a.payload i.val).live
    exact ⟨_,(u (attach (after j (a.dest i.val) b) l)).mpr ⟨i,b,l,m,rfl⟩⟩

/-- Every test between entry coverage with a vacant signal and the
full output relation has the same two component obligations. This
also holds for a satisfiable strengthening of the input assertion. -/
theorem acceptance_iff (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (a : Routes Loc I) (admissible : P ⊢ᶜ inputs a p j) (sat : ∃ r, P r)
    (enough : result a j ⊢ᶜ Q)
    (checks : Q ⊢ᶜ entries a p) :
    Triple P (forward f q s p j) Q ↔
      Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp)) ∧
      ∀ i : Active a, Triple (AtRow (request (a.dest i.val),Heap.emp))
        (fromInput (decision s)) (Atom fun v g => (∃ b, v = .bool b) ∧ emp g) := by
  constructor
  · intro full
    have free : Q ⊢ᶜ Upper (Atom fun _ h => h.get p = none) :=
      fun _ u => upper_atom.mpr fun y m => ((resource_values.mp (checks u)).1 y m).2
    obtain ⟨wait,client⟩ := (signal_split ne gate a admissible sat free).mp full
    refine ⟨wait,?_⟩
    rw [no_wait] at client
    have tail := client.after_partial (by
      intro r h x m u y run b z
      obtain ⟨dom,_,_⟩ := select_positive a (admissible h)
      have eq := accept_exit gate x (upper_atom.mp dom m)
      obtain ⟨on,rfl⟩ := (eq u y).mp run
      rw [eq,and_iff_right on])
    obtain ⟨r,h⟩ := sat
    obtain ⟨w,_,m⟩ := client.reach.run (spread_sees _) h
    have replies := recover_decisions (s := s) ne
      (by rintro _ ⟨_,rfl⟩ _; rfl) (accepted gate a admissible) ⟨w,m⟩ (tail.weaken (by
        intro u t
        obtain ⟨all,each⟩ := resource_values.mp (checks t)
        apply resource_values.mpr
        constructor
        · intro x z
          obtain ⟨⟨i,b,e⟩,f⟩ := all x z
          exact ⟨⟨_,b,⟨i,rfl⟩,e⟩,f⟩
        · rintro _ ⟨_,b,⟨i,rfl⟩,rfl⟩
          exact each _ ⟨i,b,rfl⟩))
    exact fun i => replies _ ⟨i,rfl⟩
  · rintro ⟨wait,service⟩
    exact (forward_from_logs ne gate wait a
      (fun i => log_decisions j _ _ (service i))).consequence admissible enough

/-- Even a test that does not inspect the ledger or distinguish the
different payloads recovers the contract for every original source. -/
theorem entries_iff_full (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (a : Routes Loc I) (admissible : P ⊢ᶜ inputs a p j) (sat : ∃ r, P r) :
    Triple P (forward f q s p j) (entries a p) ↔
    Triple (inputs a p j) (forward f q s p j) (result a j) := by
  obtain ⟨r,m⟩ := sat
  have t := visible_entries ne a ⟨r,admissible m⟩
  rw [acceptance_iff ne gate a admissible ⟨r,m⟩ t (fun _ h => h),
    acceptance_iff ne gate a (fun _ h => h) ⟨r,admissible m⟩ (fun _ h => h) t]


/-- From the weaker observable test recover the behavior on every
admissible input at every fixed strategy. This includes the silent
rows. The only two live results update precisely the ledger and
remove precisely the signal. -/
theorem forward_at (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (a : Routes Loc I) (admissible : P ⊢ᶜ inputs a p j) (sat : ∃ r, P r)
    (test : Triple P (forward f q s p j) (entries a p))
    {r} (u : inputs a p j r) {x} (m : r.has x) (b : Allocator Loc) (z) :
    forward f q s p j x b z ↔ flagged p true x.2 ∧
      ∃ bit, z = some (.pair x.1 (.bool bit),
        (x.2.put p none).put j (some (.pair x.1 (.bool bit)))) := by
  have w := visible_entries ne a ⟨r,u⟩
  obtain ⟨wait,reply⟩ := (acceptance_iff ne gate a admissible sat w (fun _ h => h)).mp test
  have full := (entries_iff_full ne gate a admissible sat).mp test
  rw [erase_wait wait,no_wait] at full ⊢
  obtain ⟨_,mid,_⟩ := full.reach.run (spread_sees _) u
  have ok : ¬ accept f p x b none := step_safe mid (a := b) ⟨x,m,rfl⟩
  obtain ⟨dom,hit,selected⟩ := select_positive a u
  have start := accept_exit gate x (upper_atom.mp dom m) b
  simp only [seq,extend_apply,Outcome.bind_mem,ok,and_false,false_or,start]
  have pass (on : flagged p true x.2) :
      submit (fromInput s) j (x.1,x.2.put p none) b z ↔
        ∃ bit, z = some (.pair x.1 (.bool bit),
          (x.2.put p none).put j (some (.pair x.1 (.bool bit)))) := by
    obtain ⟨_,cut,⟨v,rfl,pos⟩,_⟩ := cond_hit selected hit
    obtain ⟨i,t⟩ := (cut x).mpr ⟨m,on⟩
    obtain ⟨_,_,_,eq,e,_⟩ := pos i
    rw [eq] at t
    obtain ⟨y,l,hy,_,rfl⟩ := t
    have key : y = received p j (a.dest i.val) (a.old i.val) := (e y).mp hy
    subst y
    have cell : ((received p j (a.dest i.val) (a.old i.val)).2.join l).get j =
        some (a.old i.val) := by
      apply Heap.join_owned
      simp only [received,Heap.join_comm (cell_disjoint ne (.bool true) (a.old i.val))]
      exact Heap.join_owned (Heap.get_cell ..)
    have owned := (Heap.get_other _ none ne.symm).trans cell
    exact submit_at owned (reply i) b z
  constructor
  · rintro ⟨_,⟨on,rfl⟩,out⟩
    exact ⟨on,(pass on).mp out⟩
  · rintro ⟨on,out⟩
    exact ⟨_,⟨on,rfl⟩,(pass on).mpr out⟩

/-- After the test, any functional contract on regrouped admissible
rows supports independent framing. Its own postcondition need not
be tight. The functional contract still has to establish progress. -/
theorem frame_after_test (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (a : Routes Loc I) (admissible : P ⊢ᶜ inputs a p j) (sat : ∃ r, P r)
    (test : Triple P (forward f q s p j) (entries a p))
    {W : Ctx Loc}
    (domain : ∀ r, W r → ∀ x, r.has x → ∃ u, inputs a p j u ∧ u.has x)
    (t : Triple W (forward f q s p j) Q) (R : HCtx Loc) :
    Triple (Sep W R) (forward f q s p j) (Sep Q R) := by
  apply t.independent_on forward_prog _ R
  intro r h x m b c
  obtain ⟨_,u,v⟩ := domain r h x m
  funext z; apply propext
  have e := forward_at ne gate a admissible sat test u v
  exact (e b z).trans (e c z).symm

end
end CSL.Relay
