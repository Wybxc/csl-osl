import CSL.CommandAuditRange

/-! Replay only on complete groups for which the continuation gives
a specific visible output. The intermediate family from the original
run remains in use. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c k : Cmd Loc} {P M Q : HCtx Loc}
  {s u : Group (Heap Loc)}

/-- Recover one demanded instance of a postcondition. It is enough
that this *particular* intermediate group must give the target, even
if other inputs to the suffix expose hidden policy information. -/
theorem exact_tail (range : ∀ R, Triple P c R ↔ (M ⊢ᶜ R))
    (whole : Triple P (c ;; k) Q) (m : M s)
    (step : Triple (· = s) k (· = u)) : Q u := by
  let B := fun r => ∀ t, Triple (· = r) k (· = t) → Q t
  have ok : Triple P c M := (range M).mpr (fun _ => id)
  have test : Triple P c B := by
    intro X p
    obtain ⟨r,obs,_⟩ := ok X p
    refine ⟨r,obs,?_⟩
    intro t run
    have x := whole X p
    rw [extend_seq] at x
    obtain ⟨_,out,rfl⟩ := run (extend c X) ⟨r,obs,rfl⟩
    exact (sat_iff out _).mp x
  exact (range B).mp test m u step

namespace Settlement
variable {q r d : Loc} {A B : HCtx Loc}

/-- Pick out the approving copy of an entire product. Replaying
the late choice on this copy reconstructs exactly that product. -/
theorem mark_preimage (d : Loc) :
    let z := Value.loc d
    let D := fun b => Atom (pt z (.bool b))
    Sep (Plus (D true) (D false)) A u →
      ∃ s, Resource (pt z (.bool true)) A s ∧
        Triple (· = s) [cmd| choose(skip, *z := #false)] (· = u) := by
  intro z D full
  obtain ⟨bits,t,both,m,cut,parts⟩ := full
  let Y := Heap.cell d (.bool true)
  have hit : bits.has Y := ((flags d _).mp both _).mpr ⟨true,rfl⟩
  let s := t.image Y.join
  have pre : Resource (pt z (.bool true)) (· = t) s := by
    rw [resource_unique (pt_unique ..)]
    exact sep_cell_image d _ t (cut Y hit)
  refine ⟨s,resource_mono (fun _ e => e.symm ▸ m) pre,?_⟩
  apply (veto_mark d (· = t)).consequence
  · rintro _ rfl; exact pre
  rintro v ⟨a,_,w,rfl,_,full⟩
  have same : a = bits := Group.ext fun h =>
    ((flags d _).mp w h).trans ((flags d _).mp both h).symm
  subst a
  exact Group.ext fun h => (full h).trans (parts h).symm

/-- Any two contributions of the stated product-plus-denials
contract can actually arise. No disjointness between the two
sets of denials is needed. -/
private theorem columns_preimage (d : Loc) :
    let z := Value.loc d
    let D := fun b => Atom (pt z (.bool b))
    let no := Resource (pt z (.bool false)) B
    Plus (Sep (Plus (D true) (D false)) A) no u →
      ∃ s, Plus (Resource (pt z (.bool true)) A) no s ∧
        Triple (· = s) [cmd| choose(skip, *z := #false)] (· = u) := by
  intro z D no post
  obtain ⟨l,f,rfl,m,n⟩ := plus_iff.mp post
  obtain ⟨s,p,call⟩ := mark_preimage d m
  have fixed : Triple (· = f) [cmd| choose(skip, *z := #false)] (· = f) := by
    apply veto_fixed d
    rintro _ rfl h i
    exact decision_read n i
  refine ⟨s.union f,plus_iff.mpr ⟨s,f,rfl,p,n⟩,?_⟩
  apply (call.plus fixed).consequence
  · rintro _ rfl
    exact plus_iff.mpr ⟨_,_,rfl,rfl,rfl⟩
  · intro _ w
    obtain ⟨_,_,e,rfl,rfl⟩ := plus_iff.mp w
    exact e

/-- The product for approval and the extra denials describe all
possible public groups. This is true of any installed veto satisfying
the ordinary contract, not only of the example implementation. -/
theorem veto_public_iff (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (risk : Program k)
    (contract : let D := fun b => Upper (Atom (fun h =>
      releasable (.loc q) (.loc r) h ∧ h.get q = some (.bool b)))
      ∀ b, Triple (D b) k (Plus (D b) (D false)))
    (n : Int) (old : Value Loc) (R : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let L := retryOutcomes x
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    Triple (Resource (pt z old) (reviews x y n)) (auditedLog x y z (review x ;; k)) R ↔
      (Plus (Sep marks L) (Resource (pt z (.bool false)) L) ⊢ᶜ R) := by
  intro x y z L marks
  have made := review_source.program (fun _ => q)
  have check := review_layout q r n
  refine ⟨?_,(veto_product d made risk check contract (direct_columns q r d n old)).weaken⟩
  intro test u m
  obtain ⟨s,first,step⟩ := columns_preimage d m
  apply exact_tail (direct_public_iff qr qd rd n old) _ first step
  exact test.congr fun _ w _ i => postpone_veto d made risk check contract w i

end Settlement
end
end CSL.Cmd
