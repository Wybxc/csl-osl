import CSL.CommandRules
import CSL.CommandFrame
import CSL.CommandRenaming

/-! A successful composite can tell us what a preceding library
has to supply. Only necessary conditions are inferred here. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : HCtx Loc} {F : HProp Loc} {c k : Cmd Loc}

/-- The final group is fixed for the entire argument. The suffix
is safe on each actual intermediate occurrence, but can be silent
there. No assertion about a re-chosen policy is needed. -/
theorem before_upper (whole : Triple P (c ;; k) Q)
    (infer : ∀ s, Q s → ∀ (a : Allocator Loc) h, ¬ k h a none →
      (∀ g, k h a (some g) → s.has g) → F h) :
    Triple P c (Upper (Atom F)) := by
  intro X input
  have ok := whole X input
  rw [extend_seq] at ok
  obtain ⟨s,out,m⟩ := ok
  obtain ⟨g,j⟩ := s.live
  obtain ⟨a,h,i,_⟩ := (exit_iff out g).mp j
  let u : Group (Heap Loc) := ⟨fun y => ∃ b, extend c X b (some y),h,a,i⟩
  refine ⟨u,⟨?_,fun _ => Iff.rfl⟩,upper_atom.mpr ?_⟩
  · rintro ⟨b,bad⟩
    exact out.safe ⟨b,.inl ⟨rfl,bad⟩⟩
  · rintro y ⟨b,v⟩
    exact infer s m b y (step_safe out v) fun z w => (exit_iff out z).mpr ⟨b,y,v,w⟩


/-- Every member can use its own placement beside an admissible
caller heap. The installed contract is still applied only once.
The reflected upper bound is checked separately on each exit. -/
theorem Source.recover_upper {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    {G W : HProp Loc} (src : Source lib) (ι : Fin n → Loc)
    (place : ∀ r, P r → ∀ h, r.has h →
      ∃ f, W f ∧ h.disj f ∧ ∃ s : Embedding Loc, s.loc ∘ ι = ι ∧
        s.heap h = h.join f ∧ ∀ g, G (s.heap g) → F g)
    (installed : Triple (Resource W P) (lib ι) (Upper (Atom G))) :
    Triple P (lib ι) (Upper (Atom F)) := by
  rintro X ⟨r,m,p⟩
  let J := {h // r.has h}
  obtain ⟨f,frm⟩ := Classical.axiomOfChoice fun j : J => place r p j.val j.property
  obtain ⟨s,addr⟩ := Classical.axiomOfChoice fun j : J => (frm j).2.2
  let Y : Collect Loc (Heap Loc) := fun b z => ∃ j : J, ∃ a, X a (some j.val) ∧
    b = (s j).policy a ∧ z = some ((s j).heap j.val)
  have move (j : J) {a} (v : X a (some j.val)) :
      Y ((s j).policy a) (some ((s j).heap j.val)) := ⟨j,a,v,rfl,rfl⟩
  let joined := fun h => ∃ j : J, h = (s j).heap j.val
  obtain ⟨h,i⟩ := r.live
  let u : Group (Heap Loc) := ⟨joined,_,⟨h,i⟩,rfl⟩
  have input : Sees Y u := by
    constructor
    · rintro ⟨_,_,_,_,_,e⟩; cases e
    · intro g
      constructor
      · rintro ⟨_,j,_,_,_,e⟩
        exact ⟨j,Option.some.inj e⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨_,v⟩ := origin m j.property
        exact ⟨_,move j v⟩
  have own : Resource W P u := by
    refine ⟨r,p,?_,?_⟩
    · rintro _ ⟨j,rfl⟩
      exact ⟨_,_,(frm j).2.1,(addr j).2.1,j.property,(frm j).1⟩
    · intro x ix
      let j : J := ⟨x,ix⟩
      exact ⟨_,(frm j).2.1,(frm j).1,j,(addr j).2.1.symm⟩
  obtain ⟨v,out,bound⟩ := installed.run input own
  have same (j : J) a z := src.embed (s j) ι j.val a z
  simp only [show ∀ j, (s j).loc ∘ ι = ι from fun j => (addr j).1] at same
  let localOut := fun g => ∃ a x, X a (some x) ∧ lib ι x a (some g)
  have progress : ∃ g, localOut g := by
    obtain ⟨y,l⟩ := v.live
    obtain ⟨_,_,⟨j,a,e,rfl,id⟩,run⟩ := (exit_iff out y).mp l
    cases Option.some.inj id
    obtain ⟨(_|g),w,d⟩ := (same j a _).mp run
    · cases d
    exact ⟨g,a,j.val,e,w⟩
  refine ⟨⟨localOut,progress⟩,sees_extend m ?_ (fun _ => Iff.rfl),upper_atom.mpr ?_⟩
  · intro a x e bad
    let j : J := ⟨x,seen m e⟩
    exact step_safe out (move j e) ((same j a none).mpr ⟨none,bad,rfl⟩)
  · rintro g ⟨a,x,e,w⟩
    let j : J := ⟨x,seen m e⟩
    exact (addr j).2.2 g (upper_atom.mp bound ((exit_iff out _).mpr
      ⟨_,_,move j e,(same j a _).mpr ⟨_,w,rfl⟩⟩))

end
end CSL.Cmd
