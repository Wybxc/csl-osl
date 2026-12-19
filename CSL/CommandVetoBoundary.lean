import CSL.CommandVetoLink

/-! The calling position matters. Two services can be interchangeable
there and disagree about an owned ledger in isolation. Exposing the
private root can also hide a fault in a nominally local service. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {n : Nat}

/-- This provider removes the ledger content before the risk check.
The reference provider retains it when approval survives. -/
def redact (x y : Value Loc) : Cmd Loc :=
  [cmd| (if: *x then *y := #() else skip) ;; {veto x y}]

theorem redact_source :
    Source (fun ι : Fin 2 → Loc => redact (.loc (ι 0)) (.loc (ι 1))) :=
  .seq (.branch (.load (.port 0)) (.store (.port 1) (.lit .unit)) .skip) veto_source

theorem redact_contract (q r : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let A := fun b => Upper (Atom (fun h => releasable x y h ∧ h.get q = some (.bool b)))
    ∀ b, Triple (A b) (redact x y) (Plus (A b) (A false)) := by
  intro x y A b
  apply Triple.bind _ (veto_contract q r b)
  cases b
  · apply branch_no _ (skip_spec _)
    exact fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2
  · apply branch_yes
    · exact fun _ m => upper_atom.mpr fun _ i => (upper_atom.mp m i).2
    rw [show A true = _ from (veto_inputs q r).1]
    apply upper_exists
    intro w
    rw [hsep_comm]
    have put := assign_upper y w .unit (pt x (.bool true)) (d := val y) (e := val _)
      (fun _ _ => ⟨rfl,rfl⟩)
    apply put.weaken
    intro u m
    apply upper_atom.mpr
    intro g i
    have a := upper_atom.mp m i
    rw [hsep_comm] at a
    exact ⟨.inr ⟨.unit,a⟩,load_cell a⟩

/-- Both services can be installed by the substitution theorem,
but only one keeps an integer in the approved ledger. -/
theorem redact_visible (qr : q ≠ r) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let A := fun b => Atom (decision x y k b)
    Triple (A true) (veto x y) (Plus (A true) (A false)) ∧
      ¬ Triple (A true) (redact x y) (Plus (A true) (A false)) := by
  intro x y A
  refine ⟨veto_yes x y k,?_⟩
  intro test
  let h := (Heap.cell q (.bool true)).join (Heap.cell r (.int k))
  have first : A true (Group.one h) :=
    upper_unique (cell_unique _ _ (pt_unique _ _)) (upper_atom.mpr (by
      rintro _ rfl
      exact ⟨_,_,cell_disjoint qr _ _,rfl,by simp [x],by simp [y]⟩))
  obtain ⟨u,o,post⟩ := test.test .allFree h first
  have flag : h.get q = some (.bool true) := Heap.join_owned (Heap.get_cell ..)
  have value : h.get r = some (.int k) := by
    unfold h
    rw [Heap.join_comm (cell_disjoint qr _ _)]
    exact Heap.join_owned (Heap.get_cell ..)
  let g := h.put r (some .unit)
  have still : g.get q = some (.bool true) := (Heap.get_other _ _ qr).trans flag
  have issue : redact x y h .allFree (some g) := by
    unfold redact
    rw [seq,extend_apply,Outcome.normal]
    refine ⟨g,?_,?_⟩
    · rw [branch,show load (val x) h = _ from flag]
      change store (val y) (val .unit) h .allFree (some g)
      simp [store,y,slot_val r value,val,g]
    · unfold veto
      rw [branch,show load (val x) g = _ from still]
      exact (either_eval ..).mpr (.inl rfl)
  obtain ⟨b,m⟩ := (decision_cases post g).mp ((o.mem _).mp issue)
  cases b
  · have bad : g.get q = some (.bool false) := load_cell m
    cases Option.some.inj (still.symm.trans bad)
  · rw [show decision x y k true = hsep (pt x (.bool true)) (pt y (.int k)) from rfl,
      hsep_comm] at m
    have bad : g.get r = some (.int k) := load_cell m
    simp [g] at bad


/-- A self-assignment still requires ownership. Its target may
come from a port or from a pointer in the approved ledger. -/
def checkingVeto (x y : Value Loc) (p : Expr Loc) : Cmd Loc :=
  [cmd| (if: *x then {store p (load p)} else skip) ;; {veto x y}]

theorem checking_source {e : (Fin n → Loc) → Expr Loc} (i j : Fin n) (op : Operand e) :
    Source (fun ι => checkingVeto (.loc (ι i)) (.loc (ι j)) (e ι)) :=
  .seq (.branch (.load (.port i)) (.store op (.load op)) .skip)
    (veto_source.reindex (fun k => if k = 0 then i else j))

private theorem touch_installed {old : Value Loc} {F : HProp Loc} {Q : HCtx Loc}
    {p : Expr Loc} {b : Bool} (read : ReadOnly p)
    (data : ∀ h, F h → h.get q = some (.bool b) ∧ (b = true → p h = some (.loc d)))
    (test : Triple (Resource (pt (.loc d) old) (Upper (Atom F)))
      (auditedLog (.loc q) (.loc r) (.loc d) (veto (.loc q) (.loc r))) Q) :
    Triple (Resource (pt (.loc d) old) (Upper (Atom F)))
      (auditedLog (.loc q) (.loc r) (.loc d) (checkingVeto (.loc q) (.loc r) p)) Q := by
  apply test.congr
  intro s m h i
  have opened := open_status d old (Upper (Atom F))
  rw [resource_upper_atom (statusSlot d)] at opened
  unfold auditedLog checkingVeto
  rw [seq_assoc]
  apply same_suffix opened _ m i
  rintro _ ⟨l,f,cut,rfl,localData,t,status⟩
  obtain ⟨flag,ptr⟩ := data _ localData
  have root : (l.join f).get d = some (.loc t) := by
    rw [Heap.join_comm cut]
    exact Heap.join_owned (load_cell status)
  have first : load (val (.loc q)) (l.join f) = some (.bool b) := Heap.join_owned flag
  have one (a : Allocator Loc) (o) :
      [cmd| if: *#(Value.loc q) then {store p (load p)} else skip] (l.join f) a o ↔
        o = some (l.join f) := by
    rw [branch,first]
    cases b
    · exact Iff.rfl
    · change store p (load p) (l.join f) a o ↔ _
      simp [store,slot,load,read.frame cut (ptr rfl),root,Heap.put_same root]
  funext a o
  exact propext (seq_single _ (one a) o).symm

private theorem touch_missing {p : Expr Loc} {F : HProp Loc} {Q : HCtx Loc}
    {h : Heap Loc} (adm : F h) (flag : h.get q = some (.bool true))
    (ptr : p h = some (.loc d)) (missing : h.get d = none) :
    ¬ Triple (Upper (Atom F)) (checkingVeto (.loc q) (.loc r) p) Q := by
  intro test
  obtain ⟨_,safe,_⟩ := test.test .allFree h (upper_atom.mpr (by rintro _ rfl; exact adm))
  apply safe.safe
  apply seq_fault.mpr
  left
  rw [branch,show load (val (.loc q)) h = _ from flag]
  change store p (load p) h .allFree none
  simp [store,load,ptr,missing]


/-- Both installations have real test inputs. Name the test root
directly and test all ledger contents, or follow the ledger on
inputs restricted to that one pointer. Both pass the installed
tests, yet fail even safety in isolation on an approved ledger. -/
theorem checking_boundary (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let Q := fun w => hsep (pt x (.bool true)) (pt y w)
    let no := Upper (Atom (pt x (.bool false)))
    let I := fun P => Resource (pt z old) P
    let O := fun b => Resource (pt z (.bool b)) (Upper (Atom (fun h => ∃ p v, pt p v h)))
    let fails := fun F p =>
      let k := checkingVeto x y p
      let run := auditedLog x y z k
      (∃ u, I (Upper (Atom F)) u) ∧ (∃ u, I no u) ∧
      Triple (I (Upper (Atom F))) run (Plus (O true) (O false)) ∧
      Triple (I no) run (O false) ∧
      ∀ B, ¬ Triple (Upper (Atom F)) k B
    fails (fun h => ∃ w, Q w h) (val z) ∧ fails (Q z) (load (val y)) := by
  intro x y z Q no I O fails
  let ρ := fun j : Fin 2 => if j = 0 then q else r
  have apart : ∀ i, ρ i ≠ d := by intro i; unfold ρ; split <;> assumption
  have ref := (veto_test_iff qr qd rd veto_source ρ apart (recorded_one x)
    (fun _ => id) old).mpr (veto_contract q r)
  let h := (Heap.cell q (.bool true)).join (Heap.cell r z)
  have ledger : Q z h := ⟨_,_,cell_disjoint qr _ _,rfl,by simp [x],by simp [y]⟩
  have off : h.get d = none :=
    (Heap.join_none ..).mpr ⟨Heap.get_other _ _ qd.symm,Heap.get_other _ _ rd.symm⟩
  have entry {G : HProp Loc} {j : Heap Loc} (e : j.get d = none) (m : G j) :
      ∃ u, I (Upper (Atom G)) u := by
    unfold I
    rw [resource_upper_atom,hsep_comm]
    exact ⟨Group.one _,upper_atom.mpr (by rintro _ rfl; exact cell_intro e m)⟩
  have prove {F : HProp Loc} {p : Expr Loc}
      (atLedger : F h) (read : ReadOnly p)
      (data : ∀ g, F g → (∃ w, Q w g) ∧ p g = some z) : fails F p := by
    have access (g) (i : F g) : g.get q = some (.bool true) ∧ p g = some z := by
      obtain ⟨⟨_,a⟩,b⟩ := data g i
      exact ⟨load_cell a,b⟩
    obtain ⟨yes,reject⟩ := ref
    refine ⟨entry off atLedger,entry (j := Heap.cell q (.bool false)) (Heap.get_other _ _ qd.symm) (by simp [x]),
      touch_installed (b := true) read (fun g i => ⟨(access g i).1,fun _ => (access g i).2⟩) ?_,
      touch_installed (b := false) read (fun _ i => ⟨load_one i,by simp⟩) ?_,
      fun _ => touch_missing atLedger (access _ atLedger).1 (access _ atLedger).2 off⟩
    · apply yes.strengthen
      apply resource_mono
      intro u m
      exact upper_atom.mpr fun g i =>
        ⟨.inr (data g (upper_atom.mp m i)).1,(access g (upper_atom.mp m i)).1⟩
    · apply reject.strengthen
      apply resource_mono
      intro u m
      exact upper_atom.mpr fun _ i => ⟨.inl (upper_atom.mp m i),load_one (upper_atom.mp m i)⟩
  constructor
  · exact prove ⟨_,ledger⟩ (.val _) (fun _ i => ⟨i,rfl⟩)
  · apply prove ledger (.load (.val _))
    intro g i
    refine ⟨⟨_,i⟩,?_⟩
    unfold Q at i
    rw [hsep_comm] at i
    exact load_cell i

end
end CSL.Cmd.Settlement
