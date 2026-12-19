import CSL.CommandReceiptReset

/-! The point of the extra write is to normalize both allocation
sites. The cut at the decisions works. A cut after publication
cannot justify this later observation. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {P : HCtx Loc} {c : Cmd Loc}

/-- The old value can be correlated with the request. The command
still clears the published bit before retrying. The new write goes
before issuance, not before the initial review. -/
theorem retry_repaired (qt : q ≠ t) (made : Program c)
    (check : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (fun f => ∃ w, pt z w f) P)
      (c ;; (store (val z) (val .unit) ;;
        ((stamp x y ;; publish x z) ;; retryReceipt x y z)))
      (Lower (Upper (Atom (hsep (pt x (.bool true)) (pt z .unit))))) := by
  intro x y z
  exact (frame check made _).bind ((initialize_iff t .unit).mpr (retry_receipt_hit qt r k))

theorem repaired_source {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      lib (ι ∘ wire) ;; (store (val z) (val .unit) ;;
        ((stamp x y ;; publish x z) ;; retryReceipt x y z))) :=
  .seq (src.reindex wire) (.seq (.store (.port 2) (.lit .unit))
    (.seq issue_source retryReceipt_source))

/-- Through publication the same assertions hold even for recycled
contents. A visible assertion at this particular cut would therefore
also justify the retry when t initially holds false, which it cannot. -/
theorem no_publication_cut (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
    (made : Program c)
    (check : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    ¬ ∃ W, Triple (Resource (pt z .unit) (reviews x y k))
        (c ;; (stamp x y ;; publish x z)) W ∧
      Triple W (retryReceipt x y z)
        (Lower (Upper (Atom (hsep (pt x (.bool true)) (pt z .unit))))) := by
  intro x y z
  rintro ⟨W,before,tail⟩
  have varied := (reuse_status made check t .unit W).mpr before
  have bad := (retry_receipt_iff qr qt rt made check (.bool false)).mp
    ((varied.strengthen (resource_left (fun _ i => ⟨.bool false,i⟩))).bind tail)
  contradiction

end
end CSL.Cmd.Settlement
