import CSL.CommandPollClient
import CSL.CommandInvoiceServices
import CSL.CommandLoops
import CSL.CommandMatch

/-! What information about a poll does an invoice client actually need?
The two slots for the poll and the invoice are consumed. Only the
ledger remains observable. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : HCtx Loc} {ask pay : Cmd Loc}
  (q d a r : Value Loc) (L : Nat) (v k : Int)

/-- The credit library runs only for an approval strictly before L. -/
def collect (q d a : Value Loc) (L : Nat) (ask pay : Cmd Loc) : Cmd Loc :=
  ask ;; finish q d L pay [cmd| free(a)]

theorem collect_source {n : Nat} {c w : (Fin n → Loc) → Cmd Loc}
    (poller : Source c) (credit : Source w) (i j t : Fin n) :
    Source (fun ι => collect (.loc (ι i)) (.loc (ι j)) (.loc (ι t)) L (c ι) (w ι)) := by
  unfold collect finish
  cmd_source

private theorem paid (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) pay
      (Upper (Atom (pt r (.int (k+v)))))) :
    Triple (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L true))))
      (finish q d L pay [cmd| free(a)]) (Atom (pt r (.int (k+v)))) :=
  (finish_spec (yes := pay) (no := [cmd| free(a)]) q d L true prog spec).weaken
    (upper_unique (pt_unique _ _))

private theorem refused :
    Triple (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L false))))
      (finish q d L pay [cmd| free(a)]) (Atom (pt r (.int k))) :=
  (finish_spec (yes := pay) (no := [cmd| free(a)]) q d L false (.free (.val _))
    (dispose_upper a (.int v) (pt r (.int k)))).weaken (upper_unique (pt_unique _ _))

private theorem different (nz : v ≠ 0) :
    ∀ h, pt r (.int (k+v)) h → pt r (.int k) h → False := by
  intro h x y
  have e := (load_one x).symm.trans (load_one y)
  simp at e
  omega

/-- The complete polling requirement, assuming only well-formed replies.
For a zero invoice the two exact outputs coincide. -/
theorem payment_iff (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) pay
      (Upper (Atom (pt r (.int (k+v))))))
    (cover : Triple P ask (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k)))
      (replies q d (fun _ _ => True)))))) :
    Triple P (collect q d a L ask pay)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) ↔
    v = 0 ∨ Triple P ask (Plus
      (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L true))))
      (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L false))))) := by
  have y := paid q d a r L v k prog spec
  have n := refused (pay := pay) q d a r L v k
  by_cases nz : v = 0
  · subst v
    rw [Int.add_zero] at y ⊢
    refine ⟨fun _ => .inl rfl,fun _ => ?_⟩
    let D := fun b => hsep (hsep (pt a (.int 0)) (pt r (.int k))) (due q d L b)
    have step : Triple (Upper (Atom (fun h => ∃ b, D b h)))
        (finish q d L pay [cmd| free(a)]) (Upper (Atom (pt r (.int k)))) := by
      apply upper_exists
      rintro (_|_)
      · exact n.weaken (fun u m => ⟨u,(fun _ z => z),m⟩)
      · exact y.weaken (fun u m => ⟨u,(fun _ z => z),m⟩)
    apply (cover.bind (step.strengthen ?_)).weaken
    · intro u z
      have t := upper_unique (pt_unique _ _) z
      exact plus_iff.mpr ⟨u,u,Group.ext (fun _ => ⟨Or.inl,fun x => x.elim id id⟩),t,t⟩
    · intro s m
      apply upper_atom.mpr
      intro h z
      obtain ⟨f,g,b,rfl,p,i,x,_,t⟩ := upper_atom.mp m z
      exact ⟨_,f,g,b,rfl,p,i,x,rfl,t⟩
  · rw [or_iff_right nz]
    exact finish_iff q d L cover y n (different r v k nz)

/-- When both marginal contracts are available, the deadline test
costs just one further lower bound, for nonzero invoices. -/
theorem payment_timely_iff (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) pay
      (Upper (Atom (pt r (.int (k+v))))))
    (shape : Triple P ask (Resource (hsep (pt a (.int v)) (pt r (.int k))) (marginals q d)))
    (nz : v ≠ 0) :
    Triple P (collect q d a L ask pay)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) ↔
    Triple P ask (Lower (Upper (Atom
      (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L true))))) :=
  timely_iff q d L shape (paid q d a r L v k prog spec) (refused q d a r L v k)
    (different r v k nz)

/-- Caller-owned input for one payment. -/
def ready (q d a r : Value Loc) (v k : Int) : HProp Loc :=
  hsep (hsep (pt a (.int v)) (pt r (.int k))) (record q d 0 .unit)

/-- The client needs an evaluable guard and both slots for cleanup.
It does not require the library's full time/answer data format. -/
theorem payment_selected (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) pay
      (Upper (Atom (pt r (.int (k+v))))))
    (localAsk : Program ask)
    (response : Triple (Atom (record q d 0 .unit)) ask
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false))))) :
    Triple (Upper (Atom (ready q d a r v k))) (collect q d a L ask pay)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) := by
  apply link q d L localAsk response
  · exact (finish_selected (yes := pay) (no := [cmd| free(a)]) q d L true prog spec).weaken
      (upper_unique (pt_unique _ _))
  · exact (finish_selected (yes := pay) (no := [cmd| free(a)]) q d L false (.free (.val _))
      (dispose_upper a (.int v) (pt r (.int k)))).weaken (upper_unique (pt_unique _ _))

theorem payment (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) pay
      (Upper (Atom (pt r (.int (k+v))))))
    (localAsk : Program ask)
    (response : Triple (Atom (record q d 0 .unit)) ask
      (Plus (Upper (Atom (due q d L true))) (Upper (Atom (due q d L false))))) :
    Triple (Upper (Atom (ready q d a r v k))) (collect q d a L ask pay)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) :=
  link q d L localAsk response (paid q d a r L v k prog spec) (refused q d a r L v k)

private theorem poll_program {answer : Cmd Loc} (h : Program answer) :
    Program (poll q d answer) :=
  .loop (.equal (.load (.val _)) (.val _))
    (h.either (.store (.val _) (.arith _ (.load (.val _)) (.val _))))

theorem both_payment (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) pay
      (Upper (Atom (pt r (.int (k+v)))))) (positive : 0 < L) :
    Triple (Upper (Atom (ready q d a r v k)))
      (collect q d a L (poll q d [cmd| choose((*q := #true),(*q := #false))]) pay)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) :=
  payment q d a r L v k prog spec
    (poll_program q d ((Program.store (.val _) (.val _)).either (.store (.val _) (.val _))))
    (both_due q d positive)

theorem late_prefix :
    Triple (Upper (Atom (ready q d a r v k)))
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true])
      (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L false)))) := by
  have h := frame ((late_only q d L).strengthen (upper_unique
      (cell_unique _ _ (pt_unique _ _))))
    (poll_program q d (.store (.val _) (.select (.less (.load (.val _)) (.val _))
      (.val _) (.val _)))) (hsep (pt a (.int v)) (pt r (.int k)))
  rw [resource_upper_atom,resource_upper_atom,hsep_comm,hsep_comm (due _ _ _ _)] at h
  exact h

/-- The credit implementation can even be unsafe here: it never runs. -/
theorem late_payment (pay : Cmd Loc) :
    Triple (Upper (Atom (ready q d a r v k))) (collect q d a L
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true]) pay)
      (Atom (pt r (.int k))) :=
  (late_prefix q d a r L v k).bind (refused q d a r L v k)

theorem late_no_hit (live : ∃ s, Upper (Atom (ready q d a r v k)) s) :
    ¬ Triple (Upper (Atom (ready q d a r v k)))
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true])
      (Lower (Upper (Atom (hsep (hsep (pt a (.int v)) (pt r (.int k))) (due q d L true))))) := by
  intro hit
  obtain ⟨s,m⟩ := live
  obtain ⟨u,_,ok,t⟩ := ((late_prefix q d a r L v k).both hit).run (spread_sees _) m
  obtain ⟨h,i,y⟩ := lower_upper_atom.mp t
  exact due_disjoint q d L y (upper_atom.mp ok i)

/-- A postcondition that only asks for the two balances detects the
lost branch precisely for nonzero amounts. -/
theorem late_iff_zero (pay : Cmd Loc) (live : ∃ s, Upper (Atom (ready q d a r v k)) s) :
    Triple (Upper (Atom (ready q d a r v k))) (collect q d a L
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true]) pay)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) ↔ v = 0 := by
  have t := late_payment q d a r L v k pay
  constructor
  · intro joint
    obtain ⟨s,m⟩ := live
    obtain ⟨u,_,base,both⟩ := (t.both joint).run (spread_sees _) m
    obtain ⟨x,y,rfl,w,_⟩ := plus_iff.mp both
    obtain ⟨h,b⟩ := x.live
    exact Classical.byContradiction fun nz => different r v k nz h ((w h).mp b) ((base h).mp (.inl b))
  · rintro rfl
    rw [Int.add_zero]
    exact t.weaken (fun u b => plus_iff.mpr
      ⟨u,u,Group.ext (fun _ => ⟨Or.inl,fun x => x.elim id id⟩),b,b⟩)

end
end CSL.Cmd.Poll
