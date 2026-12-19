import CSL.CommandPrivateInput
import CSL.CommandVetoProduct

/-! Recovering the local veto contracts without a bound on names
in the ledger. Inspect only the decision at the root and the number
of remaining cells. No verdict about a single specially chosen
payload follows by treating that payload as a private input. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {n : Nat}
  {lib : (Fin n → Loc) → Cmd Loc} {s : Embedding Loc}
  {old : Value Loc} {B : HCtx Loc}

private theorem approve_iff (qr : q ≠ r) (empty : s.heap Heap.emp = Heap.emp)
    (fix : s.loc q = q) (keep : s.loc r = r) (h : Heap Loc) :
    let ok := fun g => ∃ w, hsep (pt (.loc q) (.bool true)) (pt (.loc r) w) g
    ok (s.heap h) ↔ ok h := by
  intro ok
  have form (g) : ok g ↔ ∃ w, g = (Heap.cell r w).put q (some (.bool true)) := by
    constructor
    · rintro ⟨w,p⟩
      obtain ⟨f,_,m,e⟩ := (cell_split q).mp p
      rw [pt_loc] at m
      exact ⟨w,by rw [e,m]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,cell_intro (Heap.get_other _ _ qr) (by simp)⟩
  have map (w) : s.heap ((Heap.cell r w).put q (some (.bool true))) =
      (Heap.cell r (w.mapLoc s.loc)).put q (some (.bool true)) := by
    simp [s.put,Heap.cell,empty,fix,keep]
  rw [form,form]
  constructor
  · rintro ⟨u,e⟩
    have read := s.get h r
    rw [keep,e,Heap.get_other _ _ qr.symm,Heap.get_cell] at read
    obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp read.symm
    exact ⟨w,s.heap_inj (e.trans (map w).symm)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,map w⟩

/-- The precondition ranges over every legal payload, so it covers
the displaced group too. The postcondition remembers both decisions
and the ledger footprint, not the payload's original identities. -/
theorem approve_from_audit (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (src : Source lib) (ι : Fin n → Loc) (ports : ∀ i, ι i ≠ d)
    (accept : recorded (.loc q) ⊢ᶜ B)
    (one : B ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h))) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let yes := Upper (Atom (fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h))
    let no := Upper (Atom (pt x (.bool false)))
    let mark := fun b => Resource (pt z (.bool b)) B
    Triple (Resource (pt z old) yes) (auditedLog x y z (lib ι)) (Plus (mark true) (mark false)) →
      Triple yes (lib ι) (Plus yes no) := by
  intro x y z yes no mark test
  let xs := q :: r :: List.ofFn ι
  have named (i : Fin n) : ι i ∈ xs := by simp [xs,List.mem_ofFn]
  have free : d ∉ xs := by
    simp only [xs,List.mem_cons,List.mem_ofFn]
    rintro (e|e|⟨i,e⟩)
    · exact qd e.symm
    · exact rd e.symm
    · exact ports i e
  apply src.test_away ι named free
  · intro s empty fix
    have fq := fix q (by simp [xs])
    have fr := fix r (by simp [xs])
    have right (h) : pt x (.bool false) (s.heap h) ↔ pt x (.bool false) h := by
      have e : s.heap (Heap.cell q (.bool false)) = Heap.cell q (.bool false) := by
        simp [Heap.cell,s.put,empty,fq]
      rw [pt_loc]
      exact ⟨fun m => s.heap_inj (m.trans e.symm),fun m => by rw [m,e]⟩
    constructor
    · intro u p
      apply upper_atom.mpr
      rintro _ ⟨h,i,rfl⟩
      exact (approve_iff qr empty fq fr _).mpr (upper_atom.mp p i)
    · intro u m
      obtain ⟨all,approved,refused⟩ := plus_upper_iff.mp m
      apply plus_upper_iff.mpr
      obtain ⟨_,⟨g,j,rfl⟩,pos⟩ := lower_upper_atom.mp approved
      obtain ⟨_,⟨l,k,rfl⟩,neg⟩ := lower_upper_atom.mp refused
      exact ⟨upper_atom.mpr (fun h i => (upper_atom.mp all ⟨h,i,rfl⟩).imp
        (approve_iff qr empty fq fr h).mp (right h).mp),
        lower_upper_atom.mpr ⟨g,j,(approve_iff qr empty fq fr g).mp pos⟩,
        lower_upper_atom.mpr ⟨l,k,(right l).mp neg⟩⟩
  · intro A sub safe
    apply (audit_both_for accept one qr src ι (P := A) (d := d) _ old).mp
    · exact test.strengthen (resource_mono sub)
    intro u p
    apply upper_atom.mpr
    intro h i
    obtain ⟨ys,large,hid,room⟩ := upper_atom.mp (safe p) i
    exact ⟨ys,large q (by simp [xs]),large r (by simp [xs]),fun j => large _ (named j),hid,room⟩

/-- Express the two contract inputs directly by their owned cells. -/
theorem veto_inputs (q r : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let A := fun b => Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))
    A true = Upper (Atom (fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h)) ∧
      A false = Upper (Atom (pt x (.bool false))) := by
  intro x y A
  constructor
  · apply congrArg Upper
    apply congrArg Atom
    funext h
    apply propext
    constructor
    · rintro ⟨no|yes,m⟩
      · have read : h.get q = some (.bool false) := load_one no
        cases Option.some.inj (m.symm.trans read)
      · exact yes
    · rintro ⟨w,i⟩
      exact ⟨.inr ⟨w,i⟩,load_cell i⟩
  · apply congrArg Upper
    apply congrArg Atom
    funext h
    apply propext
    constructor
    · rintro ⟨no|⟨_,yes⟩,m⟩
      · exact no
      · have read : h.get q = some (.bool true) := load_cell yes
        cases Option.some.inj (m.symm.trans read)
    · intro i
      exact ⟨.inl i,load_one i⟩

/-- The same installed root works for the entire test suite.
Choose B to ask only for one arbitrary remaining cell. The test
does not have to inspect any retry state, even on approvals. -/
theorem veto_test_iff (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (src : Source lib) (ι : Fin n → Loc) (ports : ∀ i, ι i ≠ d)
    (accept : recorded (.loc q) ⊢ᶜ B)
    (one : B ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h))) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let A := fun b => Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))
    let I := fun b => Resource (pt z old) (A b)
    let O := fun b => Resource (pt z (.bool b)) B
    let audit := auditedLog x y z (lib ι)
    (Triple (I true) audit (Plus (O true) (O false)) ∧ Triple (I false) audit (O false)) ↔
      ∀ b, Triple (A b) (lib ι) (Plus (A b) (A false)) := by
  intro x y z A I O audit
  have room : A false ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)) := by
    rw [show A false = _ from (veto_inputs q r).2]
    let xs := q :: r :: List.ofFn ι
    have free : d ∉ xs := by
      simp only [xs,List.mem_cons,List.mem_ofFn]
      rintro (e|e|⟨i,e⟩)
      · exact qd e.symm
      · exact rd e.symm
      · exact ports i e
    intro u m
    apply upper_atom.mpr
    intro h i
    exact ⟨xs,by simp [xs],by simp [xs],fun _ => by simp [xs,List.mem_ofFn],free,
      within.cell (by simp [xs]) (.bool false) (upper_atom.mp m i)⟩
  have fixed : Triple (I false) audit (O false) ↔ Triple (A false) (lib ι) (A false) :=
    audit_fixed_for accept one qr src ι room old false
  rw [fixed]
  have pos : A true = _ := (veto_inputs q r).1
  have neg : A false = _ := (veto_inputs q r).2
  constructor
  · rintro ⟨yes,no⟩ b
    cases b
    · apply no.weaken
      intro u m
      exact plus_iff.mpr ⟨u,u,Group.ext (fun _ => or_self_iff.symm),m,m⟩
    · unfold I at yes
      rw [pos] at yes
      rw [pos,neg]
      exact approve_from_audit qr qd rd src ι ports accept one old yes
  · intro localCall
    constructor
    · have step := localCall true
      rw [pos,neg] at step
      unfold I
      rw [pos]
      apply (audited_outcomes d old (src.program ι) step).weaken
      have bound : retryOutcomes x ⊢ᶜ B := fun _ m => accept (retryOutcomes_iff.mp m).1
      intro u m
      obtain ⟨s,t,rfl,a,b⟩ := plus_iff.mp m
      exact plus_iff.mpr ⟨_,_,rfl,resource_mono bound a,resource_mono bound b⟩
    · apply (localCall false).weaken
      intro _ m
      exact upper_atom.mpr fun _ i => (upper_atom.mp (plus_upper_iff.mp m).1 i).elim id id

end
end CSL.Cmd.Settlement
