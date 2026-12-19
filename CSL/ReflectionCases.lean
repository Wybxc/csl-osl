import CSL.Reflection
import CSL.Requery

/-! The input must not supply the frame address and one cannot use
an output test that singles it out. The largest allocator also does
not, by itself, establish collective progress. -/
namespace CSL.HeapLang
noncomputable section
open Requery
variable {Loc : Type} [InfiniteLoc Loc]

/-- Passing the cell's address to the library invalidates cancellation.
The extra cell repairs a fault on the empty heap. -/
theorem explicit_pointer (p : Loc) :
    BoundedBy (AtRow (.loc p,Heap.cell p .unit)) (fromInput fun x => [heap| !x])
      (fun v h => v = .unit ∧ pt (.loc p) .unit h) ∧
    ¬ BoundedBy (AtRow (.loc p,Heap.emp)) (fromInput fun x => [heap| !x])
      (fun v h => v = .unit ∧ emp h) := by
  rw [(fromInput_prog _).bound_at,(fromInput_prog _).bound_at]
  constructor
  · intro z h
    change (Raw.load (Raw.val (.loc p))).run (.loc p,Heap.cell p .unit) .allFree z at h
    rw [Raw.load_val,read_hit (Heap.get_cell ..)] at h
    exact ⟨_,h,rfl,p,rfl,rfl⟩
  · intro t
    have bad : fromInput (fun x => [heap| !x]) (.loc p,Heap.emp) .allFree none := by
      change (Raw.load (Raw.val (.loc p))).run (.loc p,Heap.emp) .allFree none
      rw [Raw.load_val]; exact (access_missing (Heap.get_emp p) ..).mpr rfl
    obtain ⟨_,e,_⟩ := t _ bad
    contradiction

def dangling : Expr Loc := [heap| let: q := ref #() in Free q ;; q]

private theorem dangling_eval (x : Row Loc) (a : Allocator Loc) (z) :
    dangling.run x a z ↔ ∃ q, a.offers x.2 q ∧ z = some (.loc q,x.2) := by
  change (Raw.letIn (Raw.ref (Raw.val .unit)) fun q =>
    Raw.letIn (Raw.release (Raw.val q)) fun _ => Raw.val q).run x a z ↔ _
  simp only [Raw.let_run,Raw.ref_val,Raw.free_val]
  exact alloc_free_eval .unit id x a z

/-- The program receives no pointer, but the requested observation
would distinguish the very name that the frame reserves. -/
theorem named_reply (p : Loc) :
    BoundedBy (AtRow (.unit,Heap.cell p .unit)) (fromInput fun _ => dangling)
      (fun v h => v ≠ .loc p ∧ pt (.loc p) .unit h) ∧
    ¬ BoundedBy (AtRow (.unit,Heap.emp)) (fromInput fun _ => dangling)
      (fun v h => v ≠ .loc p ∧ emp h) := by
  rw [(fromInput_prog _).bound_at,(fromInput_prog _).bound_at]
  constructor
  · intro z u
    obtain ⟨q,pick,e⟩ := (dangling_eval (.unit,Heap.cell p .unit) .allFree z).mp u
    refine ⟨_,e,?_,p,rfl,rfl⟩
    intro eq
    have a := Value.loc.inj eq; subst q
    have bad := Allocator.allFree.clear pick; simp at bad
  · intro t
    obtain ⟨_,e,n,_⟩ := t _ ((dangling_eval (.unit,Heap.emp) .allFree _).mpr ⟨p,rfl,rfl⟩)
    cases Option.some.inj e
    exact n rfl

/-- Return unit only if the fresh allocation reuses the released name. -/
def waitReuse : Expr Loc := [heap| if: {probe} then #() else {diverge}]

theorem waitReuse_eval (x : Row Loc) (a : Allocator Loc) (z) :
    waitReuse.run x a z ↔ reuse a x.2 true ∧ z = some (.unit,x.2) := by
  let t := (probe (Loc := Loc)).eval 0 (fun _ => .unit)
  have ok (y) (h : t.run x a y) : ∃ b, y = some (.bool b,x.2) := by
    obtain ⟨b,_,e⟩ := (probe_eval x a y).mp h
    exact ⟨b,e⟩
  have cut := Raw.if_cases (Raw.val .unit) Raw.diverge ok z
  refine cut.trans ?_
  change (probe.run x a (some (.bool true,x.2)) ∧ z = some (.unit,x.2)) ∨
    (_ ∧ False) ↔ _
  simp [probe_eval]

theorem maximal_misses_blocking :
    (∀ z, waitReuse.run (.unit,Heap.emp) (Allocator.allFree (Loc := Loc)) z ↔
      z = some (.unit,Heap.emp)) ∧
    ¬ Triple (UnitAtom (Loc := Loc) emp) waitReuse.run (fun _ => True) := by
  constructor
  · intro z; rw [waitReuse_eval,and_iff_right (reuse_all ..)]
  · rw [unit_emp]
    intro h
    obtain ⟨a,k⟩ := realize (Heap.emp (Loc := Loc)) false
    obtain ⟨y,m⟩ := h.progress a (x := (.unit,Heap.emp)) (fun _ => Iff.rfl)
    have bad := (k _).mp ((waitReuse_eval ..).mp m).1
    contradiction

end
end CSL.HeapLang
