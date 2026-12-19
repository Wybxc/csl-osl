import CSL.CommandPollPayment

/-! Nonvacuity, concrete source programs, and an arbitrary independent
caller. The four ports are the answer, retry count, invoice and ledger. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

theorem live (q d a r : Loc) (v k : Int) (distinct : [a,r,q,d].Nodup) :
    ∃ s, Upper (Atom (ready (.loc q) (.loc d) (.loc a) (.loc r) v k)) s := by
  suffices ∃ h, ready (.loc q) (.loc d) (.loc a) (.loc r) v k h from
    ⟨⟨_,this⟩,⟨_,this⟩,fun _ z => z,fun _ => Iff.rfl⟩
  rw [ready,hsep_assoc,record]
  have last : pt (.loc d) (.int 0) (Heap.cell d (.int 0)) := ⟨_,rfl,rfl⟩
  refine ⟨_,cell_intro ?_ (cell_intro ?_ (cell_intro ?_ last))⟩
  all_goals
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or,List.nodup_nil,and_true] at distinct
    simp_all [Heap.cell,Heap.put]

/-- The unbounded poll and the temporary allocation both occur in the
source. Exact final balances suffice for an independent caller frame. -/
theorem installed (L : Nat) (positive : 0 < L) :
    let client := fun ι : Fin 4 → Loc =>
      let q := Value.loc (ι 0)
      let d := Value.loc (ι 1)
      let a := Value.loc (ι 2)
      let r := Value.loc (ι 3)
      collect q d a L (poll q d [cmd| choose((*q := #true),(*q := #false))])
        [cmd| *a := alloc(*a) ;; *r := *r + **a ;; free(*a) ;; free(a)]
    Source client ∧ ∀ ι v k R,
      let r := Value.loc (ι 3)
      Triple (Sep (Upper (Atom (ready (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) r v k))) R)
        (client ι) (Sep (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) R) := by
  intro client
  have src : Source client := by
    unfold client collect poll finish
    cmd_source
  refine ⟨src,?_⟩
  intro ι v k R r
  have service := Invoices.credit_staged (.loc (ι 2)) r v k
  apply independent _ (src.program ι) tight_plus
  apply both_payment _ _ _ _ L v k _ service positive
  exact .seq (.alloc (.val _) (.load (.val _)))
    (.seq (.store (.val _) (.arith _ (.load (.val _)) (.load (.load (.val _)))))
      (.seq (.free (.load (.val _))) (.free (.val _))))

theorem direct_payment (q d a r : Value Loc) (v k : Int) {L : Nat} (positive : 0 < L) :
    Triple (Upper (Atom (ready q d a r v k)))
      (collect q d a L (poll q d [cmd| choose((*q := #true),(*q := #false))])
        [cmd| *r := *r + *a ;; free(a)])
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) :=
  both_payment q d a r L v k
    (.seq (.store (.val _) (.arith _ (.load (.val _)) (.load (.val _)))) (.free (.val _)))
    (Invoices.credit_direct a r v k) positive

/-- This source has all the same marginal guarantees at L > 0.
Its client cannot meet the same two-balance contract for a real charge. -/
theorem missed (L : Nat) :
    let client := fun ι : Fin 4 → Loc =>
      let q := Value.loc (ι 0)
      let d := Value.loc (ι 1)
      let a := Value.loc (ι 2)
      let r := Value.loc (ι 3)
      collect q d a L
        (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true])
        [cmd| *r := *r + *a ;; free(a)]
    Source client ∧ ∀ (ι : Fin 4 → Loc) (v k : Int), [ι 2,ι 3,ι 0,ι 1].Nodup →
      let r := Value.loc (ι 3)
      (Triple (Upper (Atom (ready (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) r v k)))
        (client ι) (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) ↔ v = 0) := by
  intro client
  constructor
  · unfold client collect poll finish
    cmd_source
  intro ι v k distinct r
  exact late_iff_zero _ _ _ r L v k _ (live _ _ _ _ v k distinct)

end
end CSL.Cmd.Poll
