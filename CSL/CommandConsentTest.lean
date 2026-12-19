import CSL.CommandConsent
import CSL.CommandInputTest

/-! Read the expected decision from the original heap. The client
and its allocation sites are unchanged. One pooled test now exposes
the two standalone library contracts. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {q r d : Loc}
  {lib : (Fin n → Loc) → Cmd Loc} {P : Bool → HCtx Loc} {e : Expr Loc}

/-- The classifier sees the original request. The old root value
need not be a Boolean, and may even be a dangling address. -/
theorem checked_audit_iff (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : ∀ b, P b ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (ready : ∀ b, ∃ s, P b s) (ro : ReadOnly e)
    (classify : ∀ b, P b ⊢ᶜ Upper (Atom (fun h => e h = some (.bool b))))
    (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let out := fun b => Resource (pt z (.bool b)) (recorded x)
    Triple (Resource (pt z old) (Plus (P true) (P false)))
      (checkDecision e z (auditedLog x y z (lib ι))) (Plus (out true) (out false)) ↔
      ∀ b, Triple (P b) (lib ι)
        (Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))) := by
  intro x y z out
  let I := fun b => Resource (pt z old) (P b)
  have supply (b) : ∃ s, I b s := by
    obtain ⟨s,m⟩ := ready b
    let f := Heap.cell d old
    have sep {h} (i : s.has h) : h.disj f := by
      obtain ⟨_,_,_,_,dx,whole⟩ := upper_atom.mp (room b m) i
      exact whole.disjoint fun l j => Heap.get_other _ _ (fun eq => dx (eq ▸ j))
    refine ⟨s.image (fun h => h.join f),s,m,?_,?_⟩
    · rintro _ ⟨h,i,rfl⟩
      exact ⟨h,f,sep i,rfl,i,by simp [f,z]⟩
    · exact fun h i => ⟨f,sep i,by simp [f,z],h,i,rfl⟩
  have read (b) : I b ⊢ᶜ Upper (Atom (fun h => e h = some (.bool b))) := by
    rintro _ ⟨_,m,cover,_⟩
    apply upper_atom.mpr
    intro h i
    obtain ⟨_,_,cut,rfl,j,_⟩ := cover h i
    exact ro.frame cut (upper_atom.mp (classify b m) j)
  rw [resource_plus]
  refine (checkDecision_iff (P := I) (Q := out) supply read
    (fun _ _ m => upper_atom.mpr fun _ i => decision_read m i)).trans ?_
  exact forall_congr' fun b => audited_fixed_iff qr src ι (room b) old b

theorem checked_authorize_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      checkDecision (load (val y)) z (auditedLog x y z (authorize x y))) :=
  checkDecision_source (.load (.port 1)) 2 audited_authorize_source

theorem checked_contrary_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      checkDecision (load (val y)) z (auditedLog x y z (flipBit y ;; authorize x y))) :=
  checkDecision_source (.load (.port 1)) 2 audited_contrary_source

/-- The precondition and the postcondition are the same as in
consent_both. Only the code performing the test has changed. -/
theorem checked_consent (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let I := Resource (pt z old) (Plus (Atom (consent x y true)) (Atom (consent x y false)))
    let out := fun b => Resource (pt z (.bool b)) (recorded x)
    let run := fun c => checkDecision (load (val y)) z (auditedLog x y z c)
    Triple I (run (authorize x y)) (Plus (out true) (out false)) ∧
      ¬ Triple I (run (flipBit y ;; authorize x y)) (Plus (out true) (out false)) := by
  intro x y z I out run
  let A := fun b => Resource (pt z old) (Atom (consent x y b))
  have read (b) : A b ⊢ᶜ Upper (Atom (fun h => load (val y) h = some (.bool b))) := by
    rintro _ ⟨_,m,cover,_⟩
    apply upper_atom.mpr
    intro h i
    obtain ⟨g,_,cut,rfl,j,_⟩ := cover _ i
    exact (ReadOnly.load (.val y)).frame cut (load_cell ((m g).mp j))
  have criterion (c : Cmd Loc) :
      Triple I (run c) (Plus (out true) (out false)) ↔
        ∀ b, Triple (A b) (auditedLog x y z c) (out b) := by
    unfold I
    rw [resource_plus]
    exact checkDecision_iff (P := A) (Q := out) (consent_ready qr qd rd old) read
      (fun _ _ m => upper_atom.mpr fun _ i => decision_read m i)
  exact ⟨(criterion _).mpr fun b => (consent_separates qr qd rd old b).1,
    fun test => (consent_separates qr qd rd old true).2.2 ((criterion _).mp test true)⟩

end
end CSL.Cmd.Settlement
