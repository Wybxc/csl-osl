import CSL.Footprints
import CSL.Blind
import CSL.BranchClients

/-! How much of a heap must a replacement for a cell operation handle?
The address is the input value. All three primitives have exactly the
same minimal safe heaps, even though their effects differ. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {g : Comp Loc}

theorem Heap.split_cell {h : Heap Loc} {p : Loc} {w : Value Loc}
    (m : h.get p = some w) :
    (Heap.cell p w).disj (h.put p none) ∧ h = (Heap.cell p w).join (h.put p none) := by
  constructor
  · intro q
    by_cases e : q = p
    · subst q; exact .inr (Heap.get_put ..)
    · exact .inl (Heap.get_other Heap.emp _ e)
  · apply Heap.ext; intro q
    by_cases e : q = p
    · subst q; exact m.trans (Heap.join_owned (Heap.get_cell ..)).symm
    · change _ = ((Heap.cell p w).get q).or ((h.put p none).get q)
      rw [Heap.get_other h _ e,show (Heap.cell p w).get q = none from
        Heap.get_other Heap.emp _ e]; rfl

/-- The internal operation parameter is used to share proofs for read,
write and free. Public programs still use the individual primitives. -/
theorem access_domain (op : Value Loc → Value Loc × Option (Value Loc))
    (v : Value Loc) (h : Heap Loc) :
    (∀ a, ¬ access v op (v,h) a none) ↔ ∃ p w, v = .loc p ∧ h.get p = some w := by
  constructor
  · intro ok
    by_cases valid : ∃ p, v = .loc p
    · obtain ⟨p,rfl⟩ := valid
      cases e : h.get p with
      | none =>
        exact False.elim (ok .allFree ((access_missing e op _ _ _).mpr rfl))
      | some w => exact ⟨p,w,rfl,e⟩
    · exact False.elim (ok .allFree ((access_invalid valid op _ _ _).mpr rfl))
  · rintro ⟨p,w,rfl,m⟩ a bad
    cases (access_hit m op _ a _).mp bad

/-- When safety needs one of several locations, there is no need to
pick a unique one. Each possible owned cell contributes a local test. -/
theorem minimal_one_cell {F : HProp Loc} (S : Loc → Prop)
    (domain : ∀ h, F h ↔ ∃ p w, S p ∧ h.get p = some w) (h : Heap Loc) :
    minimal F h ↔ ∃ p w, S p ∧ h = Heap.cell p w := by
  constructor
  · rintro ⟨ok,small⟩
    obtain ⟨p,w,u,m⟩ := (domain _).mp ok
    obtain ⟨d,e⟩ := Heap.split_cell m
    have r0 : h.put p none = Heap.emp := by
      apply Classical.byContradiction; intro ne
      exact small ⟨_,_,d,e,(domain _).mpr ⟨p,w,u,Heap.get_cell ..⟩,ne⟩
    exact ⟨p,w,u,by rw [e,r0,Heap.join_emp]⟩
  · rintro ⟨p,w,u,rfl⟩
    refine ⟨(domain _).mpr ⟨p,w,u,Heap.get_cell ..⟩,?_⟩
    rintro ⟨l,r,d,e,ok,ne⟩
    obtain ⟨q,b,_,m⟩ := (domain _).mp ok
    have atQ := Heap.join_owned (f := r) m
    rw [← e] at atQ
    have same : q = p := by
      apply Classical.byContradiction; intro diff
      have absent : (Heap.cell p w).get q = none := Heap.get_other Heap.emp _ diff
      rw [absent] at atQ; cases atQ
    subst q
    apply ne
    apply Heap.ext; intro z
    by_cases here : z = p
    · subst z; exact (d p).resolve_left (by rw [m]; simp)
    · have absent : (Heap.cell p w).get z = none := Heap.get_other Heap.emp _ here
      rw [e] at absent
      exact ((Heap.join_none ..).mp absent).2

theorem access_minimal (op : Value Loc → Value Loc × Option (Value Loc))
    (v : Value Loc) (h : Heap Loc) :
    minimal (fun l => ∀ a, ¬ access v op (v,l) a none) h ↔ ∃ w, pt v w h := by
  rw [minimal_one_cell (fun p => v = .loc p) (access_domain op v)]
  exact ⟨by rintro ⟨p,w,m⟩; exact ⟨w,p,m⟩,by rintro ⟨w,p,m⟩; exact ⟨p,w,m⟩⟩

private theorem access_cover (op : Value Loc → Value Loc × Option (Value Loc))
    (x : Row Loc) (ok : ∀ a, ¬ input (fun v => access v op) x a none) :
    ∃ (i : Loc × Value Loc) (r : Heap Loc), (Heap.cell i.1 i.2).disj r ∧
      x = attach (.loc i.1,Heap.cell i.1 i.2) r := by
  obtain ⟨v,h⟩ := x
  obtain ⟨p,w,rfl,m⟩ := (access_domain op v h).mp ok
  obtain ⟨d,e⟩ := Heap.split_cell m
  exact ⟨(p,w),_,d,Prod.ext rfl e⟩

private theorem refines_access (op : Value Loc → Value Loc × Option (Value Loc))
    (ψ : Value Loc → Value Loc → Value Loc → HProp Loc)
    (t : Prog (input fun p => access p op)) (u : Prog g)
    (base : ∀ p w, Triple (Atom fun x h => x = p ∧ pt p w h) (access p op) (Atom (ψ p w))) :
    Refines g (input fun p => access p op) ↔
      ∀ p w, Triple (Atom fun x h => x = p ∧ pt p w h) g (Atom (ψ p w)) := by
  have refSpec (p w : Value Loc) :
      Triple (Atom fun x h => x = p ∧ pt p w h) (input fun q => access q op) (Atom (ψ p w)) :=
    (base p w).inputAt (v := p) (fun _ a => upper_atom.mpr (fun z m => ((a z).mp m).1))
  refine ⟨fun e p w => e.triple (refSpec p w),?_⟩
  intro spec
  apply (refines_by_atoms (x := fun i : Loc × Value Loc => (.loc i.1,Heap.cell i.1 i.2))
    (ψ := fun i => ψ (.loc i.1) i.2) t u (access_cover op) ?_).mpr
  · rintro ⟨p,w⟩
    have a := spec (.loc p) w
    rw [atom_cell] at a
    exact a
  · rintro ⟨p,w⟩
    have a := refSpec (.loc p) w
    rw [atom_cell] at a
    exact a

/-- Exactly the ordinary one-cell specification. No extra side
condition to require a location or to match the policy. -/
theorem refines_read_iff (u : Prog g) :
    Refines g (input CSL.read) ↔
      ∀ p w : Value Loc, Triple (Atom fun x h => x = p ∧ pt p w h) g
        (Atom fun y h => y = w ∧ pt p w h) :=
  refines_access (fun w => (w,some w)) (fun p w y h => y = w ∧ pt p w h)
    (.input Prog.read) u (fun p w => Triple.read p w p)

theorem refines_write_iff (u : Prog g) (v : Value Loc) :
    Refines g (input fun p => CSL.write p v) ↔
      ∀ p w : Value Loc, Triple (Atom fun x h => x = p ∧ pt p w h) g (UnitAtom (pt p v)) :=
  refines_access (fun _ => (.unit,some v)) (fun p _ y h => y = .unit ∧ pt p v h)
    (.input fun p => .write p v) u (fun p w => Triple.write p w v p)

theorem refines_free_iff (u : Prog g) :
    Refines g (input CSL.free) ↔
      ∀ p w : Value Loc, Triple (Atom fun x h => x = p ∧ pt p w h) g (UnitAtom emp) :=
  refines_access (fun _ => (.unit,none)) (fun _ _ y h => y = .unit ∧ emp h)
    (.input Prog.free) u (fun p w => Triple.free p w p)

/-- Reuse the reference's independence theorem for an arbitrary
functional contract of the candidate. The reference only has to be
safe on P. The ordinary unit alternative states that obligation. -/
theorem Refines.independent {f : Comp Loc} {P Q : Ctx Loc}
    (sub : Refines g f) (hf : Prog f) (blind : Blind f)
    (safe : Triple P (CSL.either (constVal .unit) f) (fun _ => True))
    (spec : Triple P g Q) (R : HCtx Loc) : Triple (Sep P R) g (Sep Q R) := by
  have refSpec : Triple P f Q := spec.congr fun _ p x m =>
    sub x (HeapLang.wp_with_unit.mp (triple_iff_wp.mp safe p) x m)
  exact sub.triple (refSpec.independent_of_blind hf blind R)

namespace HeapLang

theorem fromInput_load :
    fromInput (Loc := Loc) (fun p => [heap| !p]) = input CSL.read := by
  funext x
  exact congrFun (Raw.load_val x.1) x

/-- Copy a reply into a fresh buffer and consume that buffer.
Both the original mailbox and the value stored in it survive. -/
def stagedRead (p : Var) : Expr Loc :=
  invoke (fun w => invoke (fun q => [heap| let: v := !q in Free q ;; v])
    [heap| ref w]) [heap| !p]

theorem staged_read_spec (p w : Value Loc) :
    Triple (Atom fun x h => x = p ∧ pt p w h) (fromInput stagedRead)
      (Atom fun v h => v = w ∧ pt p w h) := by
  let copy : Var → Expr Loc := fun y =>
    invoke (fun q => [heap| let: v := !q in Free q ;; v]) [heap| ref y]
  have localCopy : Triple (AtRow (w,.emp)) (fromInput copy) (AtRow (w,.emp)) := by
    unfold copy
    rw [fromInput_invoke]
    apply Triple.bind _ (load_release w)
    apply (Triple.alloc w w).congr
    intro r m x hx
    have eq : x = (w,Heap.emp) := (m x).mp hx
    subst x; exact congrFun (Raw.ref_val w).symm _
  change Triple _ (fromInput (fun p => invoke copy [heap| !p])) _
  rw [fromInput_invoke,fromInput_load]
  apply Triple.of_pt; rintro q rfl
  rw [atom_cell]
  have first := Triple.read (.loc q) w (.loc q)
  rw [atom_cell,atom_cell] at first
  have final := localCopy.frame_row (fromInput_prog _) (Heap.emp_disj (Heap.cell q w))
  simp only [attach,Heap.emp_join] at final
  exact first.dispatch.bind final

/-- Client substitution uses only the local specification, even for
a caller retaining the mailbox pointer to release it after the call. -/
theorem staged_refines :
    Refines (fromInput (Loc := Loc) stagedRead) (fromInput fun p => [heap| !p]) := by
  rw [fromInput_load]
  exact (refines_read_iff (fromInput_prog _)).mpr staged_read_spec

/-- The same lexical client may release the original mailbox. -/
theorem staged_cleanup (w : Value Loc) :
    Triple (Upper (Atom fun p => pt p w))
      (fromInput fun p => [heap| let: y := {stagedRead p} in Free p ;; y])
      (AtRow (w,.emp)) :=
  (lexical_refinement staged_refines (fun p y => [heap| Free p ;; y])).triple (load_release w)

/-- Arbitrary joint client obligations, including lower bounds, carry
over to a product with an arbitrary independent background. -/
theorem staged_independent (w : Value Loc) {Q : Ctx Loc}
    (spec : Triple (Upper (Atom fun p => pt p w)) (fromInput stagedRead) Q) (R : HCtx Loc) :
    Triple (Sep (Upper (Atom fun p => pt p w)) R) (fromInput stagedRead) (Sep Q R) := by
  have sub := staged_refines (Loc := Loc)
  rw [fromInput_load] at sub
  apply sub.independent (.input Prog.read) (.input Blind.read) _ spec
  have skip : Triple (Upper (Atom fun p => pt p w)) (constVal .unit) (fun _ => True) :=
    Triple.ret _ (fun _ _ => trivial)
  exact (skip.either (Triple.readInput w)).weaken (fun _ _ => trivial)

end HeapLang
end
end CSL
