import CSL.CommandPollCleanup
import CSL.CommandUnframe

/-! The payload of a late answer is unrestricted. To reveal the
actual local decision we peel off the two fixed slots and compare
the actual guard, without assuming that their payloads were fixed
by the address map. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {h : Heap Loc} {v : Value Loc}
  {F : HProp Loc} {s : Embedding Loc} {p : Loc}

namespace Poll

private theorem slots {q d : Loc} {x y : Value Loc}
    (left : s.loc q = q) (right : s.loc d = d)
    (one : ∀ f, F f → f = s.heap Heap.emp)
    (input : hsep F (hsep (pt (.loc q) x) (pt (.loc d) y)) (s.heap h)) :
    ∃ i j, hsep (pt (.loc q) i) (pt (.loc d) j) h := by
  rw [hsep_comm,hsep_assoc] at input
  obtain ⟨i,_,u,g,sep,rfl,m,t⟩ := Embedding.pull_cell left input
  obtain ⟨j,_,w,r,ok,rfl,k,e⟩ := Embedding.pull_cell right t
  have z := s.heap_inj (one _ e)
  subst r
  rw [Heap.join_emp] at sep ⊢
  exact ⟨i,j,u,w,sep,rfl,m,k⟩

/-- A successful observation is reflected by every injection fixing
the two port names. The late branch may contain any value at q. -/
theorem pull_selected {ι : Fin 2 → Loc} (wire : s.loc ∘ ι = ι)
    (one : ∀ f, F f → f = s.heap Heap.emp)
    (L : Nat) (b : Bool) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    (∃ x y, hsep F (hsep (pt q x) (pt d y)) (s.heap h)) →
    [operand| if: *d < #(Value.int L) then *q else #false] (s.heap h) = some (.bool b) →
    selected q d L b h := by
  intro q d held test
  obtain ⟨x,y,i⟩ := held
  refine ⟨slots (congrFun wire 0) (congrFun wire 1) one i,?_⟩
  let op := fun κ : Fin 2 → Loc =>
    let u := Value.loc (κ 0)
    let w := Value.loc (κ 1)
    [operand| if: *w < #(Value.int L) then *u else #false]
  have code : Operand op := .select (.less (.load (.port 1)) (.lit (.int _)))
    (.load (.port 0)) (.lit (.bool _))
  have moved := code.embed s ι h
  rw [wire] at moved
  have answer : op ι (s.heap h) = some (.bool b) := test
  rw [answer] at moved
  exact Option.map_injective (Value.mapLoc_injective s.inj)
    (show (op ι h).map (Value.mapLoc s.loc) = (some (Value.bool b)).map (Value.mapLoc s.loc)
      from moved.symm)

end Poll
end
end CSL.Cmd
