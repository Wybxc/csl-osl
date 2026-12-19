import CSL.CommandVoucherRun
import CSL.CommandSettlementCases
import CSL.CommandSettlementReplace

/-! Redeem any subset of a finite stock of equal-value vouchers. Two
very different implementations, one involving temporary storage on
every payment, produce exactly the same observable outcomes. -/
namespace CSL.Cmd.Vouchers
noncomputable section
open Settlement
variable {Loc : Type} [InfiniteLoc Loc] {c : Cmd Loc}
  (head p a q r : Value Loc) (v k : Int) (n : Nat)

/-- The customer retains the fixed denomination, approval and balance.
The payment service additionally receives an empty handle slot. -/
def till (a q r : Value Loc) (v k : Int) : HProp Loc :=
  hsep (pt a (.int v)) (decision q r k true)

private theorem till_single : ∀ ⦃h g⦄, till a q r v k h → till a q r v k g → h = g :=
  cell_unique _ _ (cell_unique _ _ (pt_unique _ _))

private theorem pay_one (pc : Program c)
    (service : Triple (Atom (request p a v)) c (Upper (Atom (ticket p a v)))) :
    Triple (Upper (Atom (hsep (pt p .unit) (till a q r v k)))) (settle p q r c)
      (Upper (Atom (hsep (pt p .unit) (till a q r v (k+v))))) := by
  have t := per_request p a q r v k true service pc
  simp only [request,hsep_assoc] at t
  exact t.weaken (fun u m => ⟨u,Group.incl_refl u,m⟩)

private theorem pay_direct :
    Triple (Upper (Atom (till a q r v k))) [cmd| *r := *r + *a]
      (Upper (Atom (till a q r v (k+v)))) := by
  simp only [till,decision,↓reduceIte,hsep_comm (pt q _) (pt r _),
    hsep_swap (pt a _) (pt r _)]
  apply assign_upper
  intro h m
  have balance := load_cell m
  rw [hsep_swap] at m
  exact ⟨rfl,by simp [arith,balance,load_cell m]⟩

/-- The index j is only a logical witness for a possible final
balance. No counter of accepted payments is stored. -/
theorem paid (pc : Program c)
    (service : Triple (Atom (request p a v)) c (Upper (Atom (ticket p a v)))) :
    Triple (Upper (Atom (hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k)))))
      (materialize head p (settle p q r c))
      (SumOf fun j : Fin (n+1) => Atom
        (hsep (pt head .unit) (hsep (pt p .unit) (till a q r v (k + j.val * v))))) :=
  materialize_spec head p (till a q r v) v (settle_program p q r pc)
    (till_single a q r v) (fun i => pay_one p a q r v i pc service) n k

/-- The counter implementation only needs p, a and r as source
ports. The head cell and the approval assertion stay in the contract
here so that both programs run in the very same caller heap. -/
theorem counted :
    Triple (Upper (Atom (hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k)))))
      (counter p [cmd| *r := *r + *a])
      (SumOf fun j : Fin (n+1) => Atom
        (hsep (pt head .unit) (hsep (pt p .unit) (till a q r v (k + j.val * v))))) := by
  have code : Program [cmd| *r := *r + *a] :=
    .store (.val _) (.arith _ (.load (.val _)) (.load (.val _)))
  have work (i) := frame (pay_direct a q r v i) code (pt head .unit)
  simp only [resource_upper_atom,hsep_comm (till _ _ _ _ _) (pt head _)] at work
  have t := counter_spec p (fun i => hsep (pt head .unit) (till a q r v i)) v code
    (fun i => cell_unique _ _ (till_single a q r v i)) work n k
  simpa only [hsep_swap (pt p _) (pt head _)] using t


variable {P Q : HCtx Loc}

/-- The count, denomination, starting balance and caller data can all
vary together. No single upper bound on the batch sizes is needed.
The suffix can inspect pointers or allocate again under the same policy. -/
theorem replace_by_counter (pc : Program c)
    (service : ∀ v, Triple (Atom (request p a v)) c (Upper (Atom (ticket p a v))))
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ (n : Nat) (v k : Int),
      hsep (hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k))) (fun _ => True) h)))
    (suffix : Cmd Loc) :
    Triple P (materialize head p (settle p q r c) ;; suffix) Q ↔
      Triple P (counter p [cmd| *r := *r + *a] ;; suffix) Q := by
  apply replace_local (I := Nat × Int × Int)
    (A := fun (n,v,k) => hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k)))
    (B := fun (n,v,k) h => ∃ j : Fin (n+1),
      hsep (pt head .unit) (hsep (pt p .unit) (till a q r v (k+j.val*v))) h)
    (materialize_program head p (settle_program p q r pc))
    (counter_program p (.store (.val _) (.arith _ (.load (.val _)) (.load (.val _)))))
  · rintro ⟨i,w,l⟩
    exact (paid head p a q r w l i pc (service w)).weaken
      (fun u m => ((sumOf_atom _ u).mp m).2)
  · rintro ⟨i,w,l⟩
    exact (counted head p a q r w l i).weaken (fun u m => ((sumOf_atom _ u).mp m).2)
  · simpa only [Prod.exists] using cover

/-- Even a coarse client postcondition admits a full independent
frame on this domain. Only the auxiliary per-batch results are tight. -/
theorem mixed_frame (pc : Program c)
    (service : ∀ v, Triple (Atom (request p a v)) c (Upper (Atom (ticket p a v))))
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ (n : Nat) (v k : Int),
      hsep (hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k))) (fun _ => True) h)))
    (spec : Triple P (materialize head p (settle p q r c)) Q) (R : HCtx Loc) :
    Triple (Sep P R) (materialize head p (settle p q r c)) (Sep Q R) := by
  apply independent_local (I := Nat × Int × Int)
    (A := fun (n,v,k) => hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k)))
    (D := fun (n,v,k) => SumOf fun j : Fin (n+1) => Atom
      (hsep (pt head .unit) (hsep (pt p .unit) (till a q r v (k+j.val*v)))))
    spec (materialize_program head p (settle_program p q r pc))
  · rintro ⟨i,w,l⟩
    exact paid head p a q r w l i pc (service w)
  · rintro ⟨_,_,_⟩
    exact tight_sumOf_atom _
  · simpa only [Prod.exists] using cover

end
end CSL.Cmd.Vouchers
