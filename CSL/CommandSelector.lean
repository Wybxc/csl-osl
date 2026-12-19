import CSL.CommandInputTest
import CSL.CommandSlotContents

/-! Replay the same request group once with each value of an owned
selector. A product is demanded only at input, never at output. -/
namespace CSL.Cmd
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] [Nonempty I] {P : HCtx Loc}
  {s : Group (Heap Loc)} {d : Loc} {c : Cmd Loc}

/-- The selector may change its value independently of the request.
The local part may itself be a correlated, non-singleton group. -/
theorem selector_suite (d : Loc) (v : I → Value Loc) (p : P s)
    (free : ∀ h, s.has h → h.get d = none) :
    let u := fun i => s.image (fun h => h.join (Heap.cell d (v i)))
    (∀ i, Resource (pt (.loc d) (v i)) P (u i)) ∧
      Sep P (Atom (fun f => ∃ i, pt (.loc d) (v i) f)) (Group.merge u) := by
  intro u
  let t := fun i => Heap.cell d (v i)
  have cut (i h) (m : s.has h) : h.disj (t i) := (beside_cell ..).mpr (free h m)
  constructor
  · intro i
    refine ⟨s,p,?_,?_⟩
    · rintro _ ⟨h,j,rfl⟩
      exact ⟨h,t i,cut i h j,rfl,j,by simp [t]⟩
    · exact fun h j => ⟨t i,cut i h j,by simp [t],h,j,rfl⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    let T : Group (Heap Loc) := ⟨fun f => ∃ j, f = t j,t i,i,rfl⟩
    refine ⟨s,T,p,?_,?_,?_⟩
    · intro f
      simp [T,t]
    · rintro h j _ ⟨k,rfl⟩
      exact cut k h j
    intro g
    constructor
    · rintro ⟨j,h,m,rfl⟩
      exact ⟨h,t j,cut j h m,rfl,m,j,rfl⟩
    · rintro ⟨h,_,_,rfl,m,j,rfl⟩
      exact ⟨j,h,m,rfl⟩

theorem selector_sum (d : Loc) (v : I → Value Loc) :
    Sep P (Atom (fun f => ∃ i, pt (.loc d) (v i) f)) ⊢ᶜ
      SumOf (fun i => Resource (pt (.loc d) (v i)) P) := by
  rintro r ⟨s,u,p,t,cross,whole⟩
  have cut (i h) (j : s.has h) : h.disj (Heap.cell d (v i)) :=
    cross h j _ ((t _).mpr ⟨i,by simp⟩)
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨_,Group.ext ?_,(selector_suite d v p (fun h j => (beside_cell ..).mp (cut i h j))).1⟩
  intro g
  rw [whole]
  constructor
  · rintro ⟨h,f,_,rfl,m,n⟩
    obtain ⟨j,k⟩ := (t f).mp n
    rw [pt_loc] at k
    exact ⟨j,h,m,by rw [k]⟩
  · rintro ⟨j,h,m,rfl⟩
    exact ⟨h,_,cut j h m,rfl,m,(t _).mpr ⟨j,by simp⟩⟩

/-- A regression suite requiring all selectors on exactly the same
requests is enough to recover all class contracts. No request group
needs to be specified uniquely. An impossible installation remains
impossible for all selectors. -/
theorem selector_iff (d : Loc) (v : I → Value Loc) {Q : I → HCtx Loc}
    (noCross : ∀ i r, Resource (pt (.loc d) (v i)) P r → ∀ j s, Q j s → ∀ a h g,
      r.has h → c h a (some g) → s.has g → i = j) :
    Triple (Sep P (Atom (fun f => ∃ i, pt (.loc d) (v i) f))) c (SumOf Q) ↔
      ∀ i, Triple (Resource (pt (.loc d) (v i)) P) c (Q i) := by
  apply input_cover_iff (selector_sum d v) _ noCross
  rintro i r ⟨s,p,parts,all⟩
  have js (h) (m : s.has h) : h.disj (Heap.cell d (v i)) ∧ r.has (h.join (Heap.cell d (v i))) := by
    obtain ⟨f,cut,w,j⟩ := all h m
    rw [pt_loc] at w
    subst f
    exact ⟨cut,j⟩
  have fill := selector_suite d v p (fun h m => (beside_cell ..).mp (js h m).1)
  refine ⟨_,Group.ext ?_,fill⟩
  intro g
  constructor
  · rintro ⟨h,m,rfl⟩
    exact (js h m).2
  · intro j
    obtain ⟨h,f,_,rfl,m,w⟩ := parts g j
    rw [pt_loc] at w
    exact ⟨h,m,by rw [w]⟩

end
end CSL.Cmd
