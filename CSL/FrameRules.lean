import CSL.FrameSources
import CSL.Judgment

/-! Ordinary contracts for common and independent framing. The public
formulas quantify ordinary parameters and assertion witnesses only. -/
namespace CSL
open HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {P Q : Ctx Loc}

/-- Every background must retain the very same specified rows.
A lower bound on an atom supplies exactly this guarantee. -/
theorem common_atom_iff (hc : Prog c) (φ : Value Loc → HProp Loc) :
    (∀ R, Triple (Sep P R) c (Lower (Sep (Atom φ) R))) ↔
      Triple P c (Lower (Atom φ)) := by
  constructor
  · intro use
    have t := use (· = Group.one Heap.emp)
    rw [sep_empty,sep_empty] at t
    exact t
  · intro t
    apply t.common hc
    rintro u ⟨w,_,a⟩
    refine ⟨w,a,?_⟩
    rintro v ⟨s,l,b⟩ _ y m
    exact l ((b y).mpr ((a y).mp m))

/-- At an upper input, fixing the argument and ordinary parameters
can be enough to fix the heap. For this class, a tight answer per
fixed case is necessary and sufficient for all product frames.
The public functional postcondition need not itself be tight. -/
theorem Triple.independent_iff_fixed {I : Type} {F : I → Value Loc → HProp Loc}
    (t : Triple (Upper (v. ∃ i, F i v)) c Q) (hc : Prog c)
    (unique : ∀ i p h g, F i p h → F i p g → h = g) :
    (∀ R, Triple (Sep (Upper (v. ∃ i, F i v)) R) c (Sep Q R)) ↔
      ∀ i p, ∃ D, Triple (v. v = p ∧ F i p) c D ∧ Tight D := by
  have fix {i p h} (m : F i p h) :
      (v. v = p ∧ F i p) = AtRow (p,h) := by
    funext r
    apply propext
    unfold Atom AtRow
    refine forall_congr' ?_
    intro x
    apply iff_congr Iff.rfl
    exact ⟨fun a => Prod.ext a.1 (unique i p _ _ a.2 m),
      by intro d; change x = (p,h) at d; subst x; exact ⟨rfl,m⟩⟩
  constructor
  · intro use i p
    by_cases live : ∃ h, F i p h
    · obtain ⟨h,w⟩ := live
      have good : Upper (v. ∃ i, F i v) (Group.one (p,h)) :=
        upper_atom.mpr (by rintro _ rfl; exact ⟨_,w⟩)
      obtain ⟨q,free⟩ := h.fresh
      obtain ⟨u,k⟩ := (t.independent_iff_atom_post hc).mp use _ good
        ⟨q,by rintro _ rfl; exact free⟩
      exact ⟨Atom (Function.curry u.has),by rw [fix w]; exact k,tight_atom _⟩
    · refine ⟨(v. v = p ∧ F i p),?_,tight_atom _⟩
      rintro X ⟨r,_,a⟩
      obtain ⟨x,m⟩ := r.live
      exact (live ⟨_,((a x).mp m).2⟩).elim
  · intro give
    apply (t.independent_iff_rows hc).mpr
    rintro ⟨p,h⟩ ⟨i,m⟩
    obtain ⟨D,d,tight⟩ := give i p
    rw [fix m,← upper_atRow] at d
    exact (d.independent_iff_rows hc).mp (d.independent hc tight) (p,h) rfl

end
end CSL
