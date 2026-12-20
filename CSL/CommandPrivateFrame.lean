import CSL.CommandPrivateInput
import CSL.CommandOpening

/-! Test a command in the presence of an identifiable caller
resource. This allows unbounded public inputs and fresh public
results. Only one usable model of the frame is needed. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
  {P Q : HCtx Loc} {F : HProp Loc} {xs : List Loc}
  {f : Heap Loc} {s : Embedding Loc} {r : Group (Heap Loc)}

theorem add_resource (model : F f) (cut : ∀ h, (s.heap h).disj f)
    (m : P (r.image s.heap)) : Resource F P (r.image (fun h => (s.heap h).join f)) := by
  refine ⟨_,m,?_,?_⟩
  · rintro _ ⟨h,i,rfl⟩
    exact ⟨_,_,cut h,rfl,⟨h,i,rfl⟩,model⟩
  · rintro _ ⟨h,i,rfl⟩
    exact ⟨_,cut h,model,h,i,rfl⟩

/-- The local part is forced when one side is the chosen test
resource. Other models need not be comparable with each other. -/
theorem strip_resource (cut : ∀ h, (s.heap h).disj f)
    (cancel : ∀ h l g : Heap Loc, h.disj f → l.disj g → F g → h.join f = l.join g → h = l)
    (m : Resource F Q (r.image (fun h => (s.heap h).join f))) : Q (r.image s.heap) := by
  obtain ⟨u,q,cover,give⟩ := m
  suffices r.image s.heap = u by rwa [this]
  apply Group.ext
  intro h
  constructor
  · rintro ⟨x,i,rfl⟩
    obtain ⟨l,g,d,e,j,v⟩ := cover _ ⟨x,i,rfl⟩
    rwa [cancel _ _ _ (cut x) d v e]
  · intro i
    obtain ⟨g,d,v,x,j,e⟩ := give h i
    exact ⟨x,j,(cancel _ _ _ (cut x) d v e.symm).symm⟩

/-- Inputs can move and results can be reflected. Neither endpoint
needs a finite bound on all the addresses in the group. -/
theorem Source.private_frame_iff (src : Source lib) (ι : Fin n → Loc)
    (ports : ∀ i, ι i ∈ xs) (model : F f) (free : ∀ p ∈ xs, f.get p = none)
    (cancel : ∀ h l g : Heap Loc, h.disj f → l.disj g → F g → h.join f = l.join g → h = l)
    (move : ∀ s : Embedding Loc, s.heap Heap.emp = Heap.emp →
      (∀ p ∈ xs, s.loc p = p) →
      (∀ u, P u → P (u.image s.heap)) ∧ (∀ u, Q (u.image s.heap) → Q u)) :
    Triple (Resource F P) (lib ι) (Resource F Q) ↔ Triple P (lib ι) Q := by
  refine ⟨fun test => ?_,fun call => frame call (src.program ι) F⟩
  obtain ⟨s,t,fix,empty,_,same,cut,place⟩ := Embedding.reserve f free
  obtain ⟨enter,back⟩ := move s empty fix
  have wire : t.loc ∘ ι = ι := funext fun i => by
    rw [Function.comp_apply,same,fix _ (ports i)]
  apply src.pull t ι _ _ (by rw [wire]; exact test)
  · intro u m
    rw [funext place]
    exact add_resource model cut (enter u m)
  · intro u m
    rw [funext place] at m
    exact back _ (strip_resource cut cancel m)

/-- Even when the contents of the cell are unknown, removing the
cell at d from a given heap recovers a unique residual heap. -/
theorem cancel_cell {d : Loc} {u v : Value Loc} {h g : Heap Loc}
    (left : h.disj (Heap.cell d u)) (right : g.disj (Heap.cell d v))
    (e : h.join (Heap.cell d u) = g.join (Heap.cell d v)) : h = g ∧ u = v := by
  rw [beside_cell] at left right
  rw [add_cell left,add_cell right] at e
  constructor
  · apply Heap.ext
    intro p
    by_cases diff : p = d
    · rw [diff,left,right]
    rw [← Heap.get_other h (some u) diff,e,Heap.get_other _ _ diff]
  · have read := congrArg (fun x => Heap.get x d) e
    simpa using read

end
end CSL.Cmd
