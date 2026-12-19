import CSL.Hiding
import CSL.Refresh
import CSL.Steps
import CSL.Witness

/-! A cache offers the old bit under label zero and the flipped bit
under label one. A client reads the cell, discarding the label. One
shared logical bit suffices. Independent summaries of the two labels
lose even a required single hit, despite complete progress. -/
namespace CSL.Cache
noncomputable section
open HeapLang Classical
variable {Loc : Type} [InfiniteLoc Loc]

def offer (p : Value Loc) : Comp Loc :=
  withParam (fun j _ => HeapLang.choose [heap| #0] [heap| j <- (!j = #false) ;; #1]) p

theorem readback_code (p : Value Loc) :
    withParam (fun j _ => [heap| let: _x :=
      {HeapLang.choose [heap| #0] [heap| j <- (!j = #false) ;; #1]} in !j]) p =
        offer p ;; CSL.read p := by
  funext x
  change (offer p ;; input (fun _ => (Raw.load (Raw.val p)).run)) x = _
  rw [Raw.load_val]; rfl

def labelled (p : Value Loc) (b : Bool) : Value Loc → HProp Loc :=
  fun v h => (v = .int 0 ∧ pt p (.bool b) h) ∨ (v = .int 1 ∧ pt p (.bool (!b)) h)

private theorem flip (p : Loc) (b : Bool) (a : Allocator Loc) (z) :
    (Raw.letIn (Raw.store (Raw.val (.loc p))
      (Raw.equal (Raw.load (Raw.val (.loc p))) (Raw.val (.bool false))))
      (fun _ => Raw.val (.int 1))).run (.unit,Heap.cell p (.bool b)) a z ↔
        z = some (.int 1,Heap.cell p (.bool (!b))) := by
  let h := Heap.cell p (.bool b)
  let t := Raw.equal (Raw.load (Raw.val (.loc p))) (Raw.val (.bool false))
  have bit (y) : t.run (.unit,h) a y ↔ y = some (.bool (!b),h) := by
    unfold t Raw.equal
    rw [Raw.binary,Raw.let_val,Raw.let_run,Raw.load_val,
      seq_single _ (read_hit (Heap.get_cell ..) _ a)]
    change y = some (.bool (decide (Value.bool (Loc := Loc) b = .bool false)),h) ↔ _
    cases b <;> simp
  have put (y) : (Raw.store (Raw.val (.loc p)) t).run (.unit,h) a y ↔
      y = some (.unit,Heap.cell p (.bool (!b))) := by
    rw [Raw.store_step (y := (.bool (!b),h)) (t := (.loc p,h)) bit (fun _ => Iff.rfl)]
    change CSL.write (.loc p) (.bool (!b)) (.loc p,h) a y ↔ _
    rw [CSL.write,access_hit (Heap.get_cell ..)]
    simp [Heap.cell]
  rw [Raw.let_step _ put]; rfl

theorem offer_spec (p : Loc) (b : Bool) :
    Triple (UnitAtom (pt (.loc p) (.bool b))) (offer (.loc p)) (Atom (labelled (.loc p) b)) := by
  rw [unit_cell]
  let changeBit : Comp Loc := withParam (fun j _ => [heap| j <- (!j = #false) ;; #1]) (.loc p)
  have e : offer (.loc p) = either (constVal (.int 0)) changeBit := by
    funext x a z; apply propext; apply exists_congr; intro i; cases i <;> rfl
  rw [e]
  have t : Triple (AtRow (.unit,Heap.cell p (.bool b))) changeBit
      (AtRow (.int 1,Heap.cell p (.bool (!b)))) := Triple.point (flip p b)
  apply ((Triple.const _ (.int 0)).either t).weaken
  rw [plus_rows]
  intro r m x
  rw [m x]
  simp [row,labelled]

private def reply (p : Value Loc) (b : Bool) (x : Value Loc) : Value Loc → HProp Loc :=
  let d := Value.bool (Loc := Loc) (if x = .int 0 then b else !b)
  fun v h => v = d ∧ pt p d h

private theorem read_at (p : Loc) (b : Bool) (x : Value Loc)
    (active : ∃ h, labelled (.loc p) b x h) :
    Triple (UnitAtom (labelled (.loc p) b x)) (constVal x ;; CSL.read (.loc p))
      (Atom (reply (.loc p) b x)) := by
  apply (Triple.fixed_arg _ _).mpr
  obtain ⟨h,t⟩ := active
  rcases t with ⟨rfl,_⟩|⟨rfl,_⟩
  · simpa [labelled,reply] using Triple.read (.loc p) (.bool b) (.int 0)
  · simpa [labelled,reply] using Triple.read (.loc p) (.bool (!b)) (.int 1)

/-- One outer bit is enough to keep the relation. It disappears
from the final contract. No row records a pair of old and new values. -/
theorem offer_read (p : Loc) :
    Triple (Alt fun b => UnitAtom (pt (.loc p) (.bool b)))
      (offer (.loc p) ;; CSL.read (.loc p)) (Atom (consistent (.loc p))) := by
  have prod : Triple (Alt fun b => UnitAtom (pt (.loc p) (.bool b))) (offer (.loc p))
      (Alt fun b => Atom (labelled (.loc p) b)) :=
    Triple.alt fun b => (offer_spec p b).weaken fun _ m => ⟨b,m⟩
  apply (prod.bind_cases (read_at p)).weaken
  rintro r ⟨b,m⟩ ⟨v,h⟩
  rw [m _]
  constructor
  · rintro ⟨x,_,e,u⟩
    exact ⟨⟨_,e⟩,e.symm ▸ u⟩
  · rintro ⟨⟨d,e⟩,t⟩
    change v = .bool d at e
    subst v
    by_cases edge : d = b
    · subst d
      refine ⟨.int 0,⟨h,.inl ⟨rfl,t⟩⟩,?_⟩
      simpa [reply] using t
    · have eq : d = !b := by cases d <;> cases b <;> simp_all
      subst d
      refine ⟨.int 1,⟨h,.inr ⟨rfl,t⟩⟩,?_⟩
      simpa [reply] using t

private def entries (p : Loc) (b c : Bool) : Cap Loc :=
  (Group.one (.int 0,Heap.cell p (.bool b))).union (Group.one (.int 1,Heap.cell p (.bool c)))

private theorem actual (p : Loc) (b : Bool) :
    Reach (Alt fun d => UnitAtom (pt (.loc p) (.bool d))) (offer (.loc p)) (entries p b (!b)) := by
  let r : Cap Loc := Group.one (Value.unit,Heap.cell p (.bool b))
  have h : UnitAtom (pt (.loc p) (.bool b)) r := by rw [unit_cell]; exact fun _ => Iff.rfl
  obtain ⟨s,k,t⟩ := (offer_spec p b).run (fixed_sees .allFree r) h
  have e : entries p b (!b) = s := by
    apply Group.ext; rintro ⟨v,g⟩; rw [t _]
    simp [entries,Group.union,Group.one,row,labelled]
  exact ⟨_,⟨r,fixed_sees .allFree r,b,h⟩,e.symm ▸ k⟩

/-- Both supports are exactly zero and one. Taking the zero column
from the first and the one column from the second invents a table
in which both cells store false. -/
private theorem mixed_entries (p : Loc) :
    recombine (Reach (Alt fun b => UnitAtom (pt (.loc p) (.bool b))) (offer (.loc p)))
      (entries p false false) := by
  rintro x ⟨h,m⟩
  rcases m with e|e
  · have u : x = .int 0 := congrArg Prod.fst e
    subst x
    refine ⟨_,actual p false,?_,?_⟩ <;> simp [entries,Group.union,Group.one,exists_or]
  · have u : x = .int 1 := congrArg Prod.fst e
    subst x
    refine ⟨_,actual p true,?_,?_⟩ <;> simp [entries,Group.union,Group.one,exists_or]

/-- The loss affects a concrete client. Even the lower bound asking
for just true rules out *any* intermediate assertion that factors
into independent heap-group conditions at the given support. -/
theorem must_keep_bit (p : Loc) {M : Ctx Loc}
    (head : Triple (Alt fun b => UnitAtom (pt (.loc p) (.bool b))) (offer (.loc p)) M)
    (tail : Triple M (CSL.read (.loc p)) (Lower (AtRow (.bool true,Heap.cell p (.bool true))))) :
    ¬ (recombine M ⊢ᶜ M) := by
  intro close
  have bad := close (recombine_mono (reach_le head) (mixed_entries p))
  obtain ⟨s,seen',out⟩ := tail.run (fixed_sees .allFree _) bad
  obtain ⟨x,h,u⟩ := (fixed_exit seen' _).mp (lower_atRow.mp out)
  rcases h with rfl|rfl <;> rw [read_hit (Heap.get_cell ..)] at u <;> cases u

theorem contract_needs_correlation (p : Loc) :
    Triple (Alt fun b => UnitAtom (pt (.loc p) (.bool b))) (offer (.loc p) ;; CSL.read (.loc p))
      (Lower (AtRow (.bool true,Heap.cell p (.bool true)))) ∧
    ¬ Triple (recombine (Reach (Alt fun b => UnitAtom (pt (.loc p) (.bool b))) (offer (.loc p))))
      (CSL.read (.loc p)) (Lower (AtRow (.bool true,Heap.cell p (.bool true)))) := by
  constructor
  · apply (offer_read p).weaken
    intro r m
    exact lower_atRow.mpr ((m _).mpr ⟨⟨true,rfl⟩,p,rfl,rfl⟩)
  · intro u
    exact must_keep_bit p ((offer_read p).reach.weaken (to_recombine _)) u (recombine_twice _)

end
end CSL.Cache

namespace CSL.HeapLang.BindCases
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- Quantifying over *all* arguments after a dependent let invents
answers even for a deterministic constant and the identity. -/
theorem absent_arguments :
    Triple (UnitAtom (Loc := Loc) emp) (constVal (.int 0))
      (Atom fun x h => x = .int 0 ∧ emp h) ∧
    (∀ x : Value Loc, Triple (UnitAtom fun h => x = .int 0 ∧ emp h)
      (constVal x ;; ret id) (Atom fun y h => y = x ∧ emp h)) ∧
    ¬ Triple (UnitAtom (Loc := Loc) emp) (constVal (.int 0) ;; ret id)
      (Atom fun y h => ∃ x, y = x ∧ emp h) := by
  refine ⟨?_,?_,?_⟩
  · rw [unit_emp]
    apply (Triple.const _ _).weaken
    intro r m u; rw [m u]; exact Prod.ext_iff
  · intro x
    apply (Triple.fixed_arg _ _).mpr
    apply (Triple.identity _).strengthen
    intro r m
    obtain ⟨u,h⟩ := r.live
    have eq := ((m u).mp h).2.1
    intro y; rw [m y]
    simp [row,eq]
  · rw [unit_emp]
    intro bad
    have m := bad.force (x := (.unit,Heap.emp)) (y := (.int 0,Heap.emp))
      .allFree (fun _ => Iff.rfl) (by intro z; change (pure _ >>= pure : Collect Loc) _ _ ↔ _; rw [bind_pure]; rfl)
    have u := (m (.int 1,Heap.emp)).mpr ⟨_,rfl,rfl⟩
    cases u

end
end CSL.HeapLang.BindCases
