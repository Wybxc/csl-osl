import CSL.Factor
import CSL.PublicCut
import CSL.Contracts

/-! Ordinary assertion tests are weaker than complete observations.
An empty outcome and one containing a fault both satisfy no assertion.
Nonempty unions make it possible to separate the two when a successful
contribution is available. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {X Y : Collect Loc}
  {c f g : Comp Loc} {S : Collect Loc → Prop} {m n : Outcome (Row Loc)}

/-- No separate success test is needed. A satisfied assertion supplies
at least one row, and the single-row questions then recover them all. -/
theorem sat_all_iff_hits :
    (∀ Q, Sat m Q ↔ Sat n Q) ↔ ∀ y, Sat m (Lower (AtRow y)) ↔ Sat n (Lower (AtRow y)) := by
  have go {Q : Ctx Loc} {u v : Outcome (Row Loc)}
      (t : ∀ y, Sat u (Lower (AtRow y)) ↔ Sat v (Lower (AtRow y))) :
      Sat u Q → Sat v Q := by
    rintro ⟨r,e,p⟩
    obtain ⟨y,h⟩ := r.live
    obtain ⟨s,d,_⟩ := (t y).mp ⟨r,e,lower_atRow.mpr h⟩
    have eq : r = s := by
      apply Group.ext
      intro x
      simpa only [sat_iff e,sat_iff d,lower_atRow] using t x
    exact ⟨s,d,eq ▸ p⟩
  refine ⟨fun u _ => u _,?_⟩
  intro h R
  exact ⟨go (Q := R) h,go (Q := R) (fun y => (h y).symm)⟩

/-- This equation applies to each individual indexed input, including
invalid ones. -/
theorem Blind.sat_wp (d : Blind g) (X : Collect Loc) (Q : Ctx Loc) :
    Sat (observe (extend g X)) Q ↔ Sat (observe X) (wp g Q) := by
  constructor
  · rintro ⟨s,h,q⟩
    have safe : ¬ observe X none := by
      rintro ⟨a,m⟩
      exact h.safe ⟨a,(Outcome.fault ..).mpr (.inl m)⟩
    obtain ⟨y,k⟩ := s.live
    obtain ⟨a,x,m,_⟩ := (exit_iff h _).mp k
    let r : Cap Loc := ⟨fun v => observe X (some v),x,a,m⟩
    have ok : Sees X r := ⟨safe,fun _ => Iff.rfl⟩
    refine ⟨r,ok,wp_iff.mpr ?_⟩
    intro Y e
    rw [d.obs e ok]
    exact ⟨_,h,q⟩
  · rintro ⟨_,h,t⟩; exact wp_iff.mp t _ h

private theorem joined_success (ok : Sat (observe (extend c Y)) (fun _ => True)) (X : Collect Loc) :
    Sat (observe (extend c (fun a w => X a w ∨ Y a w))) (fun _ => True) ↔
      ¬ observe (extend c X) none := by
  constructor
  · rintro ⟨_,m,_⟩ b
    exact m.safe ((observe_or ..).mpr (.inl b))
  · rintro safe
    obtain ⟨s,h,_⟩ := ok
    obtain ⟨y,k⟩ := s.live
    let Z : Collect Loc := fun a w => X a w ∨ Y a w
    have live : observe (extend c Z) (some y) := (observe_or ..).mpr (.inr ((h.mem y).mpr k))
    exact ⟨⟨_,y,live⟩,⟨fun m => ((observe_or ..).mp m).elim safe h.safe,fun _ => Iff.rfl⟩,trivial⟩

private theorem normalized_call (ok : ¬ observe X none) (c : Comp Loc) :
    observe (extend (fun x a z => c x a none ∨ c x a z) X) =
      fun z => observe (extend c X) none ∨ observe (extend c X) z := by
  funext z; apply propext
  simp only [observe,extend_apply,Outcome.bind_mem]
  constructor
  · rintro ⟨a,⟨_,b⟩|⟨x,h,m|n⟩⟩
    · exact (ok ⟨a,b⟩).elim
    · exact .inl ⟨a,.inr ⟨x,h,m⟩⟩
    · exact .inr ⟨a,.inr ⟨x,h,n⟩⟩
  · rintro (⟨a,⟨_,b⟩|⟨x,h,m⟩⟩|⟨a,⟨_,b⟩|⟨x,h,n⟩⟩)
    · exact (ok ⟨a,b⟩).elim
    · exact ⟨a,.inr ⟨x,h,.inl m⟩⟩
    · exact (ok ⟨a,b⟩).elim
    · exact ⟨a,.inr ⟨x,h,.inr n⟩⟩

private theorem valid_union {I : Type} (ne : Nonempty I) (U : I → Collect Loc)
    (h : ∀ i, Sat (observe (extend f (U i))) (fun _ => True)) :
    Sat (observe (extend f (fun a w => ∃ i, U i a w))) (fun _ => True) := by
  obtain ⟨i⟩ := ne
  obtain ⟨r,e,_⟩ := h i
  obtain ⟨x,k⟩ := r.live
  have m := (observe_union f U _).mpr ⟨i,(e.mem x).mpr k⟩
  refine ⟨⟨_,x,m⟩,⟨?_,fun _ => Iff.rfl⟩,trivial⟩
  intro bad
  obtain ⟨j,b⟩ := (observe_union ..).mp bad
  obtain ⟨_,d,_⟩ := h j
  exact d.safe b

/-- Each single-row membership question may initially be given its
own arbitrary translation, tested per actual input. On a domain closed
under nonempty unions they are realized by one common blind suffix.
No validity of the two calls is assumed. -/
theorem factor_hits (closed : ∀ I : Type, Nonempty I → ∀ U : I → Collect Loc,
    (∀ i, S (U i)) → S (fun a z => ∃ i, U i a z)) :
    (∀ y, ∃ R, ∀ X, S X →
      (Sat (observe (extend c X)) (Lower (AtRow y)) ↔ Sat (observe (extend f X)) R)) ↔
    ∃ g, Blind g ∧ ∀ X, S X → ∀ Q,
      (Sat (observe (extend c X)) Q ↔ Sat (observe (extend f X)) (wp g Q)) := by
  constructor
  · intro tests
    have ok (X) (s : S X) {Q} (u : Sat (observe (extend c X)) Q) :
        Sat (observe (extend f X)) (fun _ => True) := by
      obtain ⟨r,m,_⟩ := u
      obtain ⟨y,p⟩ := r.live
      obtain ⟨_,h⟩ := tests y
      obtain ⟨w,v,_⟩ := (h X s).mp ⟨r,m,lower_atRow.mpr p⟩
      exact ⟨w,v,trivial⟩
    have read (X) (p : S X) (Y) (q : S Y)
        (e : observe (extend f X) = observe (extend f Y)) :
        ∀ Q, Sat (observe (extend c X)) Q ↔ Sat (observe (extend c Y)) Q := by
      apply sat_all_iff_hits.mpr
      intro y
      obtain ⟨R,h⟩ := tests y
      rw [h X p,h Y q,e]
    by_cases live : ∃ Z, S Z ∧ Sat (observe (extend c Z)) (fun _ => True)
    · obtain ⟨Z,u,v⟩ := live
      let A (X : Collect Loc) := S X ∧ Sat (observe (extend f X)) (fun _ => True)
      have enough (X) (p : A X) : ¬ observe X none := by
        obtain ⟨_,e,_⟩ := p.2
        rintro ⟨a,h⟩; exact e.safe ⟨a,(Outcome.fault ..).mpr (.inl h)⟩
      have merge (X) (p : S X) : S (fun a w => X a w ∨ Z a w) := by
        let U (i : Bool) := cond i X Z
        have e : (fun a w => X a w ∨ Z a w) = fun a w => ∃ i, U i a w := by
          funext a w; apply propext
          constructor
          · exact fun h => h.elim (fun m => ⟨true,m⟩) (fun m => ⟨false,m⟩)
          · rintro ⟨(_|_),m⟩
            · exact .inr m
            · exact .inl m
        rw [e]
        apply closed _ inferInstance U
        intro b; cases b
        · exact u
        · exact p
      let k : Comp Loc := fun x a z => c x a none ∨ c x a z
      have dep (X) (p : A X) (Y) (q : A Y) (e : observe (extend f X) = observe (extend f Y)) :
          observe (extend k X) = observe (extend k Y) := by
        have input := read _ (merge X p.1) _ (merge Y q.1) (by
          funext z; apply propext; rw [observe_or,observe_or,e]) (fun _ => True)
        rw [joined_success v,joined_success v] at input
        unfold k
        rw [normalized_call (enough X p),normalized_call (enough Y q)]
        exact normalize_eq ⟨fun b => Classical.byContradiction fun t => input.mpr t b,
          fun b => Classical.byContradiction fun t => input.mp t b⟩ (read _ p.1 _ q.1 e)
      obtain ⟨g,d,w⟩ := factor_from_unions (S := A) (T := A) (f := f) (c := k)
        (fun _ h => h.2) (fun I ne U h =>
          ⟨closed I ne U (fun i => (h i).1),valid_union ne U (fun i => (h i).2)⟩) dep
      refine ⟨g,d,?_⟩
      intro X p Q
      by_cases m : Sat (observe (extend f X)) (fun _ => True)
      · have a : A X := ⟨p,m⟩
        have eq := w X a
        unfold k at eq
        rw [normalized_call (enough X a),extend_seq] at eq
        rw [← sat_normalize (m := observe (extend c X)),eq,d.sat_wp]
      · exact iff_of_false (fun h => m (ok _ p h)) (fun ⟨r,h,_⟩ => m ⟨r,h,trivial⟩)
    · refine ⟨bottom,fun _ _ _ => rfl,?_⟩
      intro X p Q
      refine iff_of_false (fun ⟨r,h,_⟩ => live ⟨X,p,r,h,trivial⟩) ?_
      rintro ⟨r,h,k⟩
      obtain ⟨s,m,_⟩ := wp_iff.mp k _ h
      obtain ⟨w,l⟩ := s.live
      obtain ⟨_,_,_,b⟩ := (exit_iff m w).mp l
      exact b
  · rintro ⟨g,_,h⟩ y
    exact ⟨wp g (Lower (AtRow y)),fun X s => h X s _⟩

/-- Uniform translation is equivalent to allowing a different,
unconstrained assertion for each postcondition. -/
theorem factor_assertions (closed : ∀ I : Type, Nonempty I → ∀ U : I → Collect Loc,
    (∀ i, S (U i)) → S (fun a z => ∃ i, U i a z)) :
    (∀ Q, ∃ R, ∀ X, S X →
      (Sat (observe (extend c X)) Q ↔ Sat (observe (extend f X)) R)) ↔
    ∃ g, Blind g ∧ ∀ X, S X → ∀ Q,
      (Sat (observe (extend c X)) Q ↔ Sat (observe (extend (f ;; g) X)) Q) := by
  constructor
  · intro m
    obtain ⟨g,d,e⟩ := (factor_hits (c := c) (f := f) closed).mp (fun _ => m _)
    exact ⟨g,d,fun X p Q => by rw [extend_seq,d.sat_wp,e X p]⟩
  · rintro ⟨g,d,e⟩ Q
    exact ⟨wp g Q,fun X p => by rw [e X p,extend_seq,d.sat_wp]⟩

theorem fusion_idempotent (P : Ctx Loc) : Fusion (Fusion P) = Fusion P := by
  funext r; apply propext
  refine ⟨?_,fun m => into_fusion _ m⟩
  intro p
  apply fusion_iff_tests.mpr
  intro W hit
  obtain ⟨s,d,t,m⟩ := fusion_iff_tests.mp p W hit
  obtain ⟨u,e,q,k⟩ := fusion_iff_tests.mp t W m
  exact ⟨u,Group.incl_trans e d,q,k⟩

/-- The translation is checked on the nonempty unions of admissible
entrances. It yields a common suffix for *every* postcondition at the
original precondition. The cut is for this suffix. -/
theorem cut_from_hits
    (tests : ∀ y, ∃ R, ∀ X, Sat (observe X) (Fusion P) →
      (Sat (observe (extend c X)) (Lower (AtRow y)) ↔ Sat (observe (extend f X)) R)) :
    ∃ g, Blind g ∧
      (∀ X, Sat (observe X) (Fusion P) → ∀ Q,
        Sat (observe (extend c X)) Q ↔ Sat (observe (extend (f ;; g) X)) Q) ∧
      ∀ Q, Triple P c Q ↔ HasCut P f g Q := by
  have closed (I : Type) (ne : Nonempty I) (U : I → Collect Loc)
      (u : ∀ i, Sat (observe (U i)) (Fusion P)) :
      Sat (observe (fun a w => ∃ i, U i a w)) (Fusion P) := by
    rw [← fusion_idempotent]
    exact sat_fusion_iff.mpr ⟨I,ne,U,u,rfl⟩
  obtain ⟨g,d,m⟩ := (factor_hits (c := c) (f := f)
    (S := fun X => Sat (observe X) (Fusion P)) closed).mp tests
  have agree (X) (p : Sat (observe X) (Fusion P)) (Q) :
      Sat (observe (extend c X)) Q ↔ Sat (observe (extend (f ;; g) X)) Q := by
    rw [extend_seq,d.sat_wp,m X p]
  refine ⟨g,d,agree,?_⟩
  intro Q
  rw [cut_iff_wp]
  apply forall_congr'
  intro X
  apply imp_congr_right
  rintro ⟨r,h,p⟩
  exact m X ⟨r,h,into_fusion _ p⟩ Q

end
end CSL
