import CSL.JointCoverage
import CSL.Finalization

/-! A sharp bound for the ledger client with a replaceable service.
The lower bound quantifies over *all* proposed intermediate contracts
of the stated shape, including ones other than the weakest precondition. -/
namespace CSL.Numbering
open Receipt
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : Ctx Loc} {f k : Comp Loc}

/-- Two replies can test equality of the request number. Posting and
coverage of the decisions are already closed under arbitrary unions. -/
theorem prepared_pairs (j : Loc) : ClosedUnderCovers Bool (prepared j) := by
  rw [← finalize_wp]
  have p : ClosedUnderCovers Unit (posted j) :=
    closed_unit_iff.mpr (by rw [posted_fusion]; exact fun _ h => h)
  have b := p.more (fun _ : Bool => ()) (by rintro ⟨⟩; exact ⟨false,rfl⟩)
  exact (b.both (common_key numbered unique_number)).wp _

/-- If the contract can use only implications between individual
hits, a number chosen separately for each group has to work for the
whole batch of possible calls. The converse uses policy blindness of
the finalizer to obtain a cut from the fixed-number specification. -/
theorem uniform_finalization_iff (j : Loc) :
    (∃ M, ClosedUnderCovers Unit M ∧ Triple P f M ∧
      Triple M (finalize j) (Both (posted j) sameNumber)) ↔
    ∃ n, Triple P (f ;; finalize j)
      (Both (posted j) (Upper (Atom fun v _ => numbered v n))) := by
  unfold sameNumber
  rw [uniform_bound_cut_iff (Q := posted j) (fun n v _ => numbered v n)
    (by rw [posted_fusion]; exact fun _ h => h)]
  exact exists_congr fun _ =>
    ⟨fun h => (cut_iff.mp h).1,fun h => h.cut_of_blind (finalize_blind _)⟩

/-- No choice of one-antecedent assertions at this cut works for
every request, even when the service implementation is fixed. -/
theorem ledger_pair_minimum (ok : Service k) (j : Loc) :
    (∃ M, ClosedUnderCovers Bool M ∧ Triple (pending j) (prepare k j) M ∧
      Triple M (finalize j) (Both (posted j) sameNumber)) ∧
    ¬ ∃ M, ClosedUnderCovers Unit M ∧ Triple (pending j) (prepare k j) M ∧
      Triple M (finalize j) (Both (posted j) sameNumber) := by
  refine ⟨⟨prepared j,prepared_pairs j,prepare_spec ok j,?_⟩,?_⟩
  · rw [triple_iff_wp,finalize_wp]; exact fun _ h => h
  rw [uniform_finalization_iff]
  rintro ⟨n,t⟩
  let x := before j .unit (n+1)
  let y : Row Loc := (entry (n+1) true,Heap.cell j (.unit : Value Loc))
  obtain ⟨r,u,c⟩ := (prepare_one ok j .unit (n+1)).test .allFree x (fun _ => Iff.rfl)
  obtain ⟨s,d,eq,_,p⟩ := plus_iff.mp c
  obtain ⟨a,b,e,m,_⟩ := plus_iff.mp p
  have step : prepare k j x .allFree (some y) :=
    (u.mem y).mpr (by rw [eq,e]; exact .inr (.inl ((m _).mpr rfl)))
  let z := (y.1,y.2.put j (some y.1))
  have post : finalize j y .allFree (some z) := by
    rw [finalize_eval]
    simp only [entry,reduceCtorEq,ite_false,Heap.get_cell]
    rfl
  obtain ⟨_,v,_,h⟩ := t.test .allFree x (single j .unit (n+1))
  have out : (prepare k j ;; finalize j) x .allFree (some z) := by
    rw [seq,extend_apply,Outcome.bind_mem]
    exact .inr ⟨_,step,post⟩
  have wrong := unique_number z.1 (n+1) n ⟨true,rfl⟩ (upper_atom.mp h ((v.mem z).mp out))
  omega

end
end CSL.Numbering
