# Private workspace checkpoint

## Verification status at handoff

- The previous main commit `5c1c524` passed the full build, kernel replay and audit of axioms.
- The new private frame and temporary allocation results passed module checks. The targeted Lake build completed successfully with 133 jobs for `CSL.CommandPrivateCall`, `CSL.CommandPollReflection`, `CSL.CommandPortContracts`, `CSL.CommandSettlementReplace` and `CSL.CommandVetoBoundary`. The two new imports in `CSL.lean` were registered at handoff. No new local clean build, kernel replay or project-wide audit of axioms was run for this snapshot.
- [Private frames](CSL/CommandPrivateFrame.lean) and [temporary allocation and cleanup](CSL/CommandPrivateCall.lean) contain the statements and their conditions. The latter compares contracts under input transport and output reflection for address injections fixing the declared names. It makes no general claim about deleting allocations inside a larger program.
- The separate historical branches `research/lexical-context` and `research/paired-retry` preserve earlier experiments. They are outside the current command model and were not rechecked at handoff.

## Unchecked payment draft

The following draft is preserved outside the Lean build. Its proof has not been checked. Applying the workspace result to receipt preparation and proving the corresponding installation criterion remain unfinished. No new payment theorem is claimed by this draft.

```lean
import CSL.CommandPrivateCall
import CSL.CommandPortContracts
import CSL.CommandSettlementReplace

/-! The receipt is still live at acceptance. Only the caller's
temporary cell has been returned. A check at one installation
suffices for all applications of the payment library. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {lib : (Fin 2 → Loc) → Cmd Loc}
  {s : Embedding Loc} {p a d : Loc} {P Q : HCtx Loc}

theorem ticket_move (empty : s.heap Heap.emp = Heap.emp)
    (left : s.loc p = p) (right : s.loc a = a) (n : Int) :
    let x := Value.loc p
    let y := Value.loc a
    (∀ u, Atom (request x y n) u → Atom (request x y n) (u.image s.heap)) ∧
    (∀ u, Upper (Atom (ticket x y n)) (u.image s.heap) → Upper (Atom (ticket x y n)) u) := by
  intro x y
  have keep (h) (m : request x y n h) : s.heap h = h := by
    obtain ⟨f,_,k,rfl⟩ := (cell_split p).mp m
    rw [pt_loc] at k
    subst f
    simp [s.put,Heap.cell,left,right,empty]
  constructor
  · intro u m h
    constructor
    · rintro ⟨g,i,rfl⟩
      have first := (m g).mp i
      rwa [keep g first]
    exact fun k => ⟨_,(m h).mpr k,(keep h k).symm⟩
  intro u m
  apply upper_atom.mpr
  intro h i
  obtain ⟨v,j⟩ := upper_atom.mp m ⟨h,i,rfl⟩
  obtain ⟨w,rfl,l,g,cut,rfl,ptr,k⟩ := Embedding.pull_cell left j
  obtain ⟨_,_,_,_,held,_⟩ := k
  obtain ⟨b,r⟩ := pt_address held
  obtain ⟨t,rfl⟩ : ∃ t, w = .loc t := by cases w <;> cases r; exact ⟨_,rfl⟩
  refine ⟨_,l,g,cut,rfl,ptr,?_⟩
  obtain ⟨v,e,x1,y1,dis,rfl,atT,atA⟩ := Embedding.pull_cell
    (p := t) (s := s) rfl k
  have amt := (s.value_eq v (.int n)).mp e.symm
  subst v
  refine ⟨x1,y1,dis,rfl,atT,?_⟩
  rw [pt_loc] at atA ⊢
  apply s.heap_inj
  rw [atA]
  simp [Heap.cell,s.put,empty,right]

end
end CSL.Cmd.Settlement
```
