import CSL.CommandReviewStamp
import CSL.CommandVacant
import CSL.Offers

/-! A necessary and sufficient ordinary library contract for paired
receipts. Only one member of a witnessing input group may own the
ledger. Arbitrary internal allocation remains available to the library. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r : Loc} {k : Int}
  {a d : Allocator Loc} {c : Cmd Loc} {h g : Heap Loc}
  {P : HCtx Loc} {s : Group (Heap Loc)} {F : HProp Loc}

theorem Program.offer_mono (made : Program c) (sub : d ≤ a)
    (m : c h d (some g)) : c h a (some g) := by
  have u : lift c (.unit,h) d (some (.unit,g)) :=
    (lift_some ..).mpr ⟨m,rfl⟩
  exact ((lift_some ..).mp (made.prog.finite_evidence.mono sub u)).1

namespace Settlement

/-- Reserve r throughout. On the common allocation heap offer one
address different from the one used by the distinguished request. -/
private theorem apart_offers (qr : q ≠ r) (b : Loc) :
    ∃ d : Allocator Loc, (∀ f, ¬ d.offers f r) ∧ ¬ d.offers (Heap.cell q .unit) b := by
  obtain ⟨e,distinct⟩ := InfiniteLoc.fresh [b,q,r]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  let f := Heap.cell r .unit
  let α := prefer (fun _ : Heap Loc => e)
  refine ⟨α.down f,?_,?_⟩
  · intro u offer
    have vacant := (α.down f).clear offer
    have dis : u.disj f := ((Heap.emp_disj u).put vacant _).symm
    rw [Allocator.down_offers _ dis] at offer
    have free := ((Heap.join_none ..).mp (α.clear offer)).2
    simp [f] at free
  · have free : ((Heap.cell q .unit).join f).get e = none :=
      (Heap.join_none ..).mpr ⟨Heap.get_other _ _ distinct.2.1,Heap.get_other _ _ distinct.2.2⟩
    rw [Allocator.down_offers α (show (Heap.cell q .unit).disj f from cell_disjoint qr _ _)]
    exact fun o => distinct.1 ((prefer_free free b).mp o).symm

private theorem owner_outputs (qr : q ≠ r) (made : Program c)
    (all : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false))))
    (pair : Triple P (c ;; stamp (.loc q) (.loc r)) (paired (.loc q)))
    (inp : P s) (here : s.has h) (alone : ∀ y, s.has y → y ≠ h → y.get r = none)
    (a : Allocator Loc) (v : Bool) :
    ∃ g, c h a (some g) ∧ decision (.loc q) (.loc r) k v g := by
  obtain ⟨d,single,sub⟩ := a.select
  obtain ⟨b,pick⟩ := d.ready (Heap.cell q .unit)
  obtain ⟨e,never,diff⟩ := apart_offers qr b
  let X : Collect Loc (Heap Loc) := fun δ z =>
    (δ = d ∧ z = some h) ∨ (δ = e ∧ ∃ y, s.has y ∧ y ≠ h ∧ z = some y)
  have obs : Sees X s := by
    constructor
    · rintro ⟨_,⟨_,bad⟩|⟨_,_,_,_,bad⟩⟩ <;> contradiction
    intro y
    constructor
    · rintro ⟨_,⟨_,eq⟩|⟨_,x,m,_,eq⟩⟩
      · cases Option.some.inj eq; exact here
      · cases Option.some.inj eq; exact m
    · intro m
      by_cases same : y = h
      · exact ⟨d,.inl ⟨rfl,congrArg some same⟩⟩
      · exact ⟨e,.inr ⟨rfl,y,m,same,rfl⟩⟩
  obtain ⟨t,out,m⟩ := all.run obs inp
  have heard := pair X ⟨s,obs,inp⟩
  rw [extend_seq,stamp_iff out m] at heard
  obtain ⟨p,both⟩ := heard
  have eq : p = b := by
    obtain ⟨δ,y,i,yes,offer⟩ := both true
    obtain ⟨x,⟨rfl,_⟩|⟨rfl,z,u,away,eq⟩,run⟩ := step.mp i
    · exact single offer pick
    cases Option.some.inj eq
    have absent := made.unoffered never (alone _ u away) run
    have owns : y.get r = some (.int k) := by
      simp only [decision,↓reduceIte] at yes
      rw [hsep_comm] at yes
      exact load_cell yes
    cases absent.symm.trans owns
  subst p
  obtain ⟨δ,y,i,what,offer⟩ := both v
  obtain ⟨x,⟨rfl,equ⟩|⟨rfl,_⟩,run⟩ := step.mp i
  · cases Option.some.inj equ
    exact ⟨y,made.offer_mono sub run,what⟩
  · exact (diff offer).elim

private theorem decision_one {v : Bool}
    (m : decision (.loc q) (.loc r) k v h) (u : decision (.loc q) (.loc r) k v g) :
    h = g := by
  cases v
  · simp only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp] at m u
    exact pt_unique _ _ m u
  · exact cell_unique _ _ (pt_unique _ _) m u

/-- The extra contract is sufficient by focusing on a real member.
For necessity each F heap needs just one legal group in which the
other members lack the ledger. No global fixed support or policy
independence assumption is required. -/
theorem paired_iff (qr : q ≠ r) (made : Program c)
    (all : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false))))
    (hit : P ⊢ᶜ Lower (Upper (Atom F)))
    (alone : ∀ h, F h → ∃ s, P s ∧ s.has h ∧ ∀ y, s.has y → y ≠ h → y.get r = none) :
    Triple P (c ;; stamp (.loc q) (.loc r)) (paired (.loc q)) ↔
      Triple (Upper (Atom F)) c (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))) := by
  refine ⟨?_,paired_via all hit⟩
  rintro pair X ⟨u,obs,pre⟩
  obtain ⟨h,m⟩ := u.live
  obtain ⟨s,p,t,only⟩ := alone h (upper_atom.mp pre m)
  obtain ⟨a,x⟩ := origin obs m
  obtain ⟨v,_,post⟩ := all.run (spread_sees s) p
  refine ⟨v,sees_extend obs ?_ ?_,post⟩
  · intro δ y i
    obtain ⟨l,d,o,_⟩ := alone y (upper_atom.mp pre (seen obs i))
    obtain ⟨_,view,_⟩ := all.run (spread_sees l) d
    exact step_safe view (a := δ) ⟨y,o,rfl⟩
  · intro g
    rw [decision_cases post]
    constructor
    · rintro ⟨b,d⟩
      obtain ⟨w,go,e⟩ := owner_outputs qr made all pair p t only a b
      rw [decision_one d e]
      exact ⟨a,h,x,go⟩
    · rintro ⟨δ,y,i,run⟩
      obtain ⟨l,d,o,_⟩ := alone y (upper_atom.mp pre (seen obs i))
      obtain ⟨_,view,both⟩ := all.run (spread_sees l) d
      exact (decision_cases both g).mp ((exit_iff view g).mpr ⟨δ,y,⟨y,o,rfl⟩,run⟩)

/-- For the three-state review protocol, the extra requirement is
an ordinary triple on the positive-score input, with the very same
joint postcondition as the complete protocol. -/
theorem review_paired_iff (qr : q ≠ r) (made : Program c)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    Triple (reviews (.loc q) (.loc r) k) (c ;; stamp (.loc q) (.loc r)) (paired (.loc q)) ↔
      Triple (Atom (hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k)))) c
        (Plus (Atom (decision (.loc q) (.loc r) k true))
          (Atom (decision (.loc q) (.loc r) k false))) := by
  let F := hsep (pt (.loc q) (.int 1)) (pt (.loc r) (.int k))
  have focus : reviews (.loc q) (.loc r) k ⊢ᶜ Lower (Upper (Atom F)) := by
    intro s m
    obtain ⟨i,l,rfl,_,live⟩ := plus_iff.mp m
    obtain ⟨u,v,rfl,y,_⟩ := plus_iff.mp live
    obtain ⟨h,t⟩ := u.live
    exact lower_upper_atom.mpr ⟨h,.inr (.inl t),(y h).mp t⟩
  have alone (h) (m : F h) : ∃ s, reviews (.loc q) (.loc r) k s ∧ s.has h ∧
      ∀ y, s.has y → y ≠ h → y.get r = none := by
    let i := Heap.cell q .unit
    let l := Heap.cell q (.int 0)
    have single : Atom F (Group.one h) :=
      upper_unique (cell_unique _ _ (pt_unique _ _)) (upper_atom.mpr (by rintro _ rfl; exact m))
    refine ⟨(Group.one i).union ((Group.one h).union (Group.one l)),?_,.inr (.inl rfl),?_⟩
    · exact plus_iff.mpr ⟨_,_,rfl,by rw [pt_loc,atom_one],
        plus_iff.mpr ⟨_,_,rfl,single,by rw [pt_loc,atom_one]⟩⟩
    · rintro y (e|e|e) ne
      · change y = i at e; subst y; exact Heap.get_other _ _ qr.symm
      · exact (ne e).elim
      · change y = l at e; subst y; exact Heap.get_other _ _ qr.symm
  rw [paired_iff qr made all focus alone]
  exact ⟨fun t => t.strengthen (fun s m => ⟨s,Group.incl_refl _,m⟩),
    fun t => t.strengthen (upper_unique (cell_unique _ _ (pt_unique _ _)))⟩

end Settlement
end
end CSL.Cmd
