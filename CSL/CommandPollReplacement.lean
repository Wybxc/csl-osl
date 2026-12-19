import CSL.CommandPollBounded
import CSL.CommandPollCases
import CSL.CommandPollObservation
import CSL.CommandReplacement

/-! Swapping whole collection protocols before an arbitrary continuation.
The two pollers need not agree at the intermediate cut. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : HCtx Loc} {c w : Cmd Loc}
  {q d a r : Value Loc} {start L T : Nat}

/-- The exact two balances are enough even when the amounts, initial
balances, private state and policies vary together across inputs. -/
theorem replace (lc : Program c) (rc : Program w)
    (left : ∀ v k, Triple (Upper (Atom (ready q d a r v k))) c
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))))
    (right : ∀ v k, Triple (Upper (Atom (ready q d a r v k))) w
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))))
    (inputs : P ⊢ᶜ Upper (Atom (fun h => ∃ v k, hsep (ready q d a r v k) (fun _ => True) h)))
    (suffix : Cmd Loc) : Triple P (c ;; suffix) Q ↔ Triple P (w ;; suffix) Q := by
  have out (v k : Int) : Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k))) ⊢ᶜ
      Atom (fun h => pt r (.int (k+v)) h ∨ pt r (.int k) h) := by
    intro s m
    obtain ⟨x,y,rfl,u,t⟩ := plus_iff.mp m
    exact fun h => or_congr (u h) (t h)
  apply replace_local (A := fun i : Int × Int => ready q d a r i.1 i.2)
    lc rc (fun i => (left _ _).weaken (out i.1 i.2))
    (fun i => (right _ _).weaken (out i.1 i.2)) _ suffix
  intro s m
  apply upper_atom.mpr
  intro h i
  obtain ⟨v,k,t⟩ := upper_atom.mp (inputs m) i
  exact ⟨(v,k),t⟩

/-- Only an approval can arrive from the service. The timeout supplies
the unpaid case. The credit command uses a fresh temporary copy. -/
def limited (start T L : Nat) (ι : Fin 4 → Loc) : Cmd Loc :=
  let q := Value.loc (ι 0)
  let d := Value.loc (ι 1)
  let a := Value.loc (ι 2)
  let r := Value.loc (ι 3)
  collect q d a L (bounded q d T (attempt q d start))
    [cmd| *a := alloc(*a) ;; *r := *r + **a ;; free(*a) ;; free(a)]

theorem limited_source (start T L : Nat) : Source (limited (Loc := Loc) start T L) := by
  unfold limited collect finish bounded attempt
  cmd_source

theorem limited_spec (ι : Fin 4 → Loc) (ne : ι 0 ≠ ι 1) (lt : start < L) (le : L ≤ T) (v k : Int) :
    let r := Value.loc (ι 3)
    Triple (Upper (Atom (ready (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) r v k))) (limited start T L ι)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) := by
  intro r
  let q := Value.loc (ι 0)
  let d := Value.loc (ι 1)
  let a := Value.loc (ι 2)
  have localPoll := (attempt_iff T ne start L).mpr ⟨lt,le⟩
  let θ : Fin 2 → Loc := fun i => if i = 0 then ι 0 else ι 1
  have src := (attempt_source T start).program θ
  exact payment_selected q d a r L v k
    (by repeat' constructor)
    (Invoices.credit_staged a r v k) src localPoll

/-- With an actual nonzero invoice, this implementation works
precisely when at least one open round precedes the cutoff and the
pending sentinel is never read as a Boolean. -/
theorem limited_iff (ι : Fin 4 → Loc) (distinct : [ι 2,ι 3,ι 0,ι 1].Nodup)
    (start T L : Nat) (v k : Int) (nz : v ≠ 0) :
    let r := Value.loc (ι 3)
    Triple (Upper (Atom (ready (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) r v k))) (limited start T L ι)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) ↔ start < L ∧ L ≤ T := by
  intro r
  let θ : Fin 2 → Loc := fun i => if i = 0 then ι 0 else ι 1
  have ne : ι 0 ≠ ι 1 := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or,List.nodup_nil,and_true] at distinct
    exact distinct.2.2
  have cut := selected_iff (attempt_source T start) θ (ι 2) (ι 3) distinct L v k nz
    (by repeat' constructor)
    (Invoices.credit_staged (.loc (ι 2)) r v k)
  exact Iff.trans cut (attempt_iff T ne start L)

/-- Replace the unbounded service and direct credit together.
The suffix may allocate again under the policy of the same execution. -/
theorem limit_retries (ι : Fin 4 → Loc) (ne : ι 0 ≠ ι 1) (lt : start < L) (le : L ≤ T)
    (suffix : Cmd Loc) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    let a := Value.loc (ι 2)
    let r := Value.loc (ι 3)
    let old := collect q d a L (poll q d [cmd| choose((*q := #true),(*q := #false))])
      [cmd| *r := *r + *a ;; free(a)]
    (P ⊢ᶜ Upper (Atom (fun h => ∃ v k, hsep (ready q d a r v k) (fun _ => True) h))) →
    (Triple P (old ;; suffix) Q ↔ Triple P (limited start T L ι ;; suffix) Q) := by
  intro q d a r old inputs
  have src : Source (fun θ : Fin 4 → Loc =>
      let q := Value.loc (θ 0)
      let d := Value.loc (θ 1)
      let a := Value.loc (θ 2)
      let r := Value.loc (θ 3)
      collect q d a L (poll q d [cmd| choose((*q := #true),(*q := #false))])
        [cmd| *r := *r + *a ;; free(a)]) := by
    unfold collect poll finish
    cmd_source
  exact replace (src.program ι) ((limited_source start T L).program ι)
    (fun v k => direct_payment _ _ _ _ v k (by omega)) (limited_spec ι ne lt le) inputs suffix

end
end CSL.Cmd.Poll
