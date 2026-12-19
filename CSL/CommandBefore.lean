import CSL.CommandRules
import CSL.CommandRequirement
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


/-- Relate the two complete output groups without fixing one
placement for the entire input. The two coverage obligations are
used for upper bounds and for genuine witnesses respectively. -/
private theorem recover_group {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    {W : HProp Loc} (src : Source lib) (ι : Fin n → Loc)
    (E : Heap Loc → Heap Loc → Prop)
    (place : ∀ r, P r → ∀ h, r.has h →
      ∃ f, W f ∧ h.disj f ∧ ∃ s : Embedding Loc, s.loc ∘ ι = ι ∧
        s.heap h = h.join f ∧ ∀ g, E g (s.heap g))
    (installed : Triple (Resource W P) (lib ι) Q)
    (back : ∀ u v : Group (Heap Loc), Q v →
      (∀ g, u.has g → ∃ y, v.has y ∧ E g y) →
      (∀ y, v.has y → ∃ g, u.has g ∧ E g y) → R u) :
    Triple P (lib ι) R := by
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
  refine ⟨⟨localOut,progress⟩,sees_extend m ?_ (fun _ => Iff.rfl),back _ v bound ?_ ?_⟩
  · intro a x e bad
    let j : J := ⟨x,seen m e⟩
    exact step_safe out (move j e) ((same j a none).mpr ⟨none,bad,rfl⟩)
  · rintro g ⟨a,x,e,w⟩
    let j : J := ⟨x,seen m e⟩
    exact ⟨_,(exit_iff out _).mpr ⟨_,_,move j e,(same j a _).mpr ⟨_,w,rfl⟩⟩,
      (addr j).2.2 g⟩
  · intro y i
    obtain ⟨_,_,⟨j,a,e,rfl,id⟩,run⟩ := (exit_iff out y).mp i
    cases Option.some.inj id
    obtain ⟨(_|g),w,d⟩ := (same j a _).mp run
    · cases d
    cases Option.some.inj d
    exact ⟨g,⟨a,j.val,e,w⟩,(addr j).2.2 g⟩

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
  apply recover_group src ι (fun g y => G y → F g) place installed
  intro u v q forward _
  apply upper_atom.mpr
  intro g i
  obtain ⟨_,j,ok⟩ := forward g i
  exact ok (upper_atom.mp q j)

/-- A readable classification can reflect both required contributions
without imposing a common support on all input heaps. -/
theorem Source.recover_plus {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    {A B G W : HProp Loc} (src : Source lib) (ι : Fin n → Loc)
    (place : ∀ r, P r → ∀ h, r.has h →
      ∃ f, W f ∧ h.disj f ∧ ∃ s : Embedding Loc, s.loc ∘ ι = ι ∧
        s.heap h = h.join f ∧ ∀ g, (A (s.heap g) → F g) ∧ (B (s.heap g) → G g))
    (installed : Triple (Resource W P) (lib ι) (Plus (Upper (Atom A)) (Upper (Atom B)))) :
    Triple P (lib ι) (Plus (Upper (Atom F)) (Upper (Atom G))) := by
  apply recover_group src ι (fun g y => (A y → F g) ∧ (B y → G g)) place installed
  intro u v p forward back
  obtain ⟨bound,l,r⟩ := plus_upper_iff.mp p
  apply plus_upper_iff.mpr
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ?_,lower_upper_atom.mpr ?_⟩
  · intro g i
    obtain ⟨_,j,a,b⟩ := forward g i
    exact (upper_atom.mp bound j).imp a b
  · obtain ⟨y,j,w⟩ := lower_upper_atom.mp l
    obtain ⟨_,i,a,_⟩ := back y j
    exact ⟨_,i,a w⟩
  · obtain ⟨y,j,w⟩ := lower_upper_atom.mp r
    obtain ⟨_,i,_,b⟩ := back y j
    exact ⟨_,i,b w⟩

end
end CSL.Cmd
