import CSL.CommandReviewRequirement

/-! A risk check may veto a positive score. Negative scores still
produce their usual rejection. Both implementations meet the same
complete review contract. Their receipt guarantees can differ. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r : Loc} {k : Int} {c : Cmd Loc}

/-- Only an approval can be vetoed. On a veto the ledger is released. -/
def veto (x y : Value Loc) : Cmd Loc :=
  [cmd| if: *x then choose(skip,(free(y) ;; *x := #false)) else skip]

theorem veto_source :
    Source (fun ι : Fin 2 → Loc => veto (.loc (ι 0)) (.loc (ι 1))) := by
  unfold veto
  cmd_source

theorem reviewed_source :
    Source (fun ι : Fin 2 → Loc => review (.loc (ι 0)) ;; veto (.loc (ι 0)) (.loc (ι 1))) :=
  .seq (review_source.reindex (fun _ => (0 : Fin 2))) veto_source

theorem review_positive (x y : Value Loc) (k : Int) :
    Triple (Atom (hsep (pt x (.int 1)) (pt y (.int k)))) (review x)
      (Atom (decision x y k true)) := by
  unfold review
  apply Triple.bind
  · apply loop_done
    intro s m
    exact upper_atom.mpr (fun h u => by simp [equal,load_cell ((m h).mp u),val])
  · simp only [decision,↓reduceIte]
    apply assign
    intro h m
    simp [less,val,load_cell m]

theorem veto_yes (x y : Value Loc) (k : Int) :
    Triple (Atom (decision x y k true)) (veto x y)
      (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) := by
  apply branch_yes
  · intro s m
    exact upper_atom.mpr (fun h u => load_cell ((m h).mp u))
  apply (skip_spec _).either
  have giveUp : Triple (Atom (decision x y k true)) [cmd| free(y)] (Atom (pt x (.bool true))) := by
    simp only [decision,↓reduceIte]
    rw [hsep_comm]
    exact ((dispose_upper y (.int k) (pt x (.bool true))).strengthen
      (fun s m => ⟨s,Group.incl_refl _,m⟩)).weaken (upper_unique (pt_unique _ _))
  have reset := assign emp x (.bool true) (.bool false) (e := val _) (fun _ _ => rfl)
  rw [hsep_emp] at reset
  exact giveUp.bind reset

theorem reviewed_spec (x y : Value Loc) (k : Int) :
    Triple (reviews x y k) (review x ;; veto x y)
      (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) := by
  have no : Triple (Atom (decision x y k false)) (veto x y) (Atom (decision x y k false)) := by
    apply branch_no _ (skip_spec _)
    intro s m
    exact upper_atom.mpr (fun h u => load_cell ((m h).mp u))
  apply (review_spec x y k).bind
  apply ((veto_yes x y k).plus no).weaken
  intro s m
  obtain ⟨l,b,rfl,both,n⟩ := plus_iff.mp m
  obtain ⟨u,v,rfl,yes,denied⟩ := plus_iff.mp both
  have eq : (u.union v).union b = u.union v := by
    apply Group.ext
    exact fun h => ⟨fun t => t.elim id (fun i => .inr ((denied h).mpr ((n h).mp i))),Or.inl⟩
  rw [eq]
  exact plus_iff.mpr ⟨_,_,rfl,yes,denied⟩

theorem veto_paired (qr : q ≠ r) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (reviews x y k) ((review x ;; veto x y) ;; stamp x y) (paired x) := by
  intro x y
  let ι := fun i : Fin 2 => if i = 0 then q else r
  exact (review_paired_iff qr (reviewed_source.program ι) (reviewed_spec x y k)).mpr
    ((review_positive x y k).bind (veto_yes x y k))

theorem plain_unpaired (qr : q ≠ r) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    ¬ Triple (reviews x y k) (review x ;; stamp x y) (paired x) := by
  intro x y t
  have bad := (review_paired_iff qr (review_source.program (fun _ => q)) (review_spec x y k)).mp t
  let h := (Heap.cell q (.int 1)).join (Heap.cell r (.int k))
  have own : Atom (hsep (pt x (.int 1)) (pt y (.int k))) (Group.one h) := by
    apply upper_unique (cell_unique _ _ (pt_unique _ _))
    apply upper_atom.mpr
    rintro _ rfl
    exact ⟨_,_,cell_disjoint qr _ _,rfl,by simp [x],by simp [y]⟩
  obtain ⟨s,_,ok,both⟩ := ((review_positive x y k).both bad).test .allFree h own
  obtain ⟨g,m,f⟩ := decision_present both false
  have yes : g.get q = some (.bool true) := load_cell ((ok g).mp m)
  have no : g.get q = some (.bool false) := load_cell f
  cases Option.some.inj (yes.symm.trans no)


/-- All correct providers have the same visible joint output group
on this precondition. Even the provider with a veto cannot prove the
paired guarantee through an assertion solely on that intermediate group. -/
theorem no_review_cut (qr : q ≠ r)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    ¬ ∃ W, Triple (reviews (.loc q) (.loc r) k) c W ∧
      Triple W (stamp (.loc q) (.loc r)) (paired (.loc q)) := by
  rintro ⟨W,first,last⟩
  apply plain_unpaired qr k
  apply Triple.bind _ last
  rintro X ⟨s,obs,m⟩
  obtain ⟨u,_,joint,w⟩ := (all.both first).run obs m
  obtain ⟨v,out,both⟩ := (review_spec _ _ k).run obs m
  have same : v = u := Group.ext fun h =>
    (decision_cases both h).trans (decision_cases joint h).symm
  exact ⟨v,out,same.symm ▸ w⟩

/-- Intake itself provides the missing common source. This result
allows any provider with the ordinary three-state contract, including
one whose separate review does not guarantee paired receipts. -/
theorem paired_after_intake
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Upper (Atom (request x y k))) ((intake x y ;; c) ;; stamp x y) (paired x) := by
  intro x y
  have step := ((intake_spec x y k).bind all).strengthen
    (upper_unique (cell_unique _ _ (pt_unique _ _)))
  exact paired_via step (fun s m => ⟨s,Group.incl_refl _,m⟩) step

end
end CSL.Cmd.Settlement
