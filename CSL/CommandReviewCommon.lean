import CSL.CommandReviewLocal

/-! The contract for *one* shared receipt differs from the one for
*all* receipts. The extra local test here uses just a positive score. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {n : Nat} {lib : (Fin n → Loc) → Cmd Loc} {c : Cmd Loc}

theorem reserved_positive {s : Group (Heap Loc)} (p : Resource (pt (.loc t) .unit)
    (reviews (.loc q) (.loc r) k) s) :
    Lower (Upper (Atom (hsep (hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k)))
      (pt (.loc t) .unit)))) s := by
  obtain ⟨_,m,_,give⟩ := p
  obtain ⟨_,_,rfl,_,u⟩ := plus_iff.mp m
  obtain ⟨l,_,rfl,w,_⟩ := plus_iff.mp u
  obtain ⟨h,i⟩ := l.live
  obtain ⟨f,d,b,j⟩ := give h (.inr (.inl i))
  exact lower_upper_atom.mpr ⟨_,j,h,f,d,rfl,(w h).mp i,b⟩

theorem positive_common (qt : q ≠ t) (made : Program c)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))))
    (yes : Triple (Atom (hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k)))) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (reviews x y k))
      (c ;; (stamp x y ;; publish x z)) (Lower (issued x z)) := by
  intro x y z
  have check := frame (yes.strengthen (upper_unique (cell_unique _ _ (pt_unique _ _))))
    made (pt z .unit)
  rw [resource_upper_atom] at check
  exact issued_via qt (frame all made _) (fun _ p => reserved_positive p) check

/-- Pull back policy offers as well as heap results. The common
address need not be one of the fixed names in the input contract. -/
theorem local_common_iff (src : Source lib) (ι : Fin n → Loc)
    (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (ports : ∀ i, ι i ≠ t)
    (all : Triple (reviews (.loc q) (.loc r) k) (lib ι)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (reviews x y k))
        (lib ι ;; (stamp x y ;; publish x z)) (Lower (issued x z)) ↔
      Triple (Atom (hsep (pt x (.int 1)) (pt y (.int k)))) (lib ι)
        (Plus (Atom (decision x y k true)) (Atom (decision x y k false))) := by
  intro x y z
  have made := src.program ι
  refine ⟨?_,positive_common qt made all⟩
  intro common
  apply (review_paired_iff qr made all).mp
  rintro X ⟨s,m,p⟩
  obtain ⟨v,out,joint⟩ := all.run m p
  rw [extend_seq,stamp_iff out joint]
  obtain ⟨e,fix,wire,base,framed⟩ := review_beside qt rt ι ports k
  have move := src.embed e ι
  rw [wire] at move
  let Y : Collect Loc (Heap Loc) := fun δ z =>
    ∃ a h, X a (some h) ∧ δ = e.policy a ∧ z = some (e.heap h)
  have placed : Sees Y (s.image e.heap) := by
    constructor
    · rintro ⟨_,_,_,_,_,bad⟩; contradiction
    intro g
    constructor
    · rintro ⟨_,a,h,u,_,eq⟩
      exact ⟨h,seen m u,Option.some.inj eq⟩
    · rintro ⟨h,i,rfl⟩
      obtain ⟨a,u⟩ := origin m i
      exact ⟨_,a,h,u,rfl,rfl⟩
  obtain ⟨_,obs,dec⟩ := (frame all made _).run placed (framed s p)
  obtain ⟨_,view,_,someAddr⟩ := publication qt obs dec
  have result := common Y ⟨_,placed,framed s p⟩
  rw [extend_seq,sat_iff view,someAddr] at result
  obtain ⟨b,both⟩ := result
  have pull (w) : ∃ j, b = e.loc j ∧ ∃ a h, extend (lib ι) X a (some h) ∧
      decision x y k w h ∧ a.offers (Heap.cell q .unit) j := by
    obtain ⟨δ,g,i,d,o⟩ := both w
    obtain ⟨_,⟨a,h,u,rfl,eq⟩,run⟩ := step.mp i
    cases Option.some.inj eq
    obtain ⟨(_|l),answer,back⟩ := (move h a _).mp run
    · cases back
    cases Option.some.inj back
    rw [← base,e.offers] at o
    obtain ⟨j,take,same⟩ := o
    have atL : extend (lib ι) X a (some l) := step.mpr ⟨h,u,answer⟩
    exact ⟨j,same,a,l,atL,reflect_decision fix joint (seen out atL) d,take⟩
  obtain ⟨j,same,_⟩ := pull true
  refine ⟨j,fun w => ?_⟩
  obtain ⟨l,eq,a⟩ := pull w
  exact e.inj (eq.symm.trans same) ▸ a

end
end CSL.Cmd.Settlement
