import CSL.FactorTests

/-! A version of the representation test using only a shared upper
bound and one required hit per requested row. This criterion works on
arbitrary families of actual entrances, without any union assumption. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c f g : Comp Loc} {S : Collect Loc → Prop}

/-- Only one safety predicate is needed for all target rows. Off the
safe rows, an additional normal answer cannot satisfy any assertion. -/
theorem Blind.wp_row (d : Blind g) (y : Row Loc) :
    wp g (Lower (AtRow y)) =
      Both (Upper (Atom fun v h => ¬ g (v,h) .allFree none))
           (Lower (Upper (Atom fun v h => g (v,h) .allFree (some y)))) := by
  funext r; apply propext
  have h := spread_sees (Loc := Loc) r
  rw [← sat_iff h (wp g _),← d.sat_wp]
  constructor
  · rintro ⟨s,e,t⟩
    obtain ⟨a,x,m,u⟩ := (exit_iff e y).mp (lower_atRow.mp t)
    rw [d x a .allFree] at u
    exact ⟨upper_atom.mpr (fun w l => step_safe e (x := w) (a := .allFree) ⟨w,l,rfl⟩),
      lower_upper_atom.mpr ⟨x,seen h m,u⟩⟩
  · rintro ⟨safe,t⟩
    obtain ⟨x,m,k⟩ := lower_upper_atom.mp t
    have hit : observe (extend g (spread r)) (some y) :=
      ⟨.allFree,step.mpr ⟨x,⟨x,m,rfl⟩,k⟩⟩
    refine ⟨⟨_,y,hit⟩,⟨safe_extend h ?_,fun _ => Iff.rfl⟩,lower_atRow.mpr hit⟩
    intro a w u
    rw [d w a .allFree]
    exact upper_atom.mp safe (seen h u)

/-- Characterizes a blind semantic factor modulo satisfaction of
ordinary assertions. No extra operators for the group interpreter. -/
theorem factor_bounds_iff :
    (∃ g, Blind g ∧ ∀ X, S X → ∀ Q,
      (Sat (observe (extend c X)) Q ↔ Sat (observe (extend (f ;; g) X)) Q)) ↔
    ∃ (A : Value Loc → HProp Loc) (B : Row Loc → Value Loc → HProp Loc),
      ∀ X, S X → ∀ y, (Sat (observe (extend c X)) (Lower (AtRow y)) ↔
        Sat (observe (extend f X)) (Both (Upper (Atom A)) (Lower (Upper (Atom (B y)))))) := by
  constructor
  · rintro ⟨g,d,w⟩
    refine ⟨fun v h => ¬ g (v,h) .allFree none,fun y v h => g (v,h) .allFree (some y),?_⟩
    intro X p y
    rw [w X p,extend_seq,d.sat_wp,d.wp_row]
  · rintro ⟨A,B,h⟩
    let g : Comp Loc := fun x _ z => match z with
      | none => ¬ row A x
      | some y => row (B y) x
    have d : Blind g := fun _ _ _ => rfl
    refine ⟨g,d,?_⟩
    intro X p
    apply sat_all_iff_hits.mpr
    intro y
    have safe : (fun v h => ¬ g (v,h) .allFree none) = A := by
      funext v h; apply propext; exact Classical.not_not
    rw [h X p,extend_seq,d.sat_wp,d.wp_row,safe]
    rfl

/-- No search over assertions or decoders is necessary for the semantic
criterion. Collect the middle rows of all successful calls to c. These
rows must all be safe for any decoder. An entrance wholly within that
region has to be respected when testing which row forces a target.
A target not attainable at any successful entrance needs no witness. -/
theorem factor_by_exits_iff :
    (∃ g, Blind g ∧ ∀ X, S X → ∀ Q,
      (Sat (observe (extend c X)) Q ↔ Sat (observe (extend (f ;; g) X)) Q)) ↔
    let A := fun v h => ∃ X, S X ∧ Sat (observe (extend c X)) (fun _ => True) ∧
      observe (extend f X) (some (v,h))
    ∀ X, S X → ∀ y, Sat (observe (extend c X)) (Lower (AtRow y)) →
      Sat (observe (extend f X)) (Upper (Atom A)) ∧
      ∃ w, observe (extend f X) (some w) ∧ ∀ Y, S Y →
        Sat (observe (extend f Y)) (Upper (Atom A)) → observe (extend f Y) (some w) →
          Sat (observe (extend c Y)) (Lower (AtRow y)) := by
  rw [factor_bounds_iff]
  let A := fun v h => ∃ X, S X ∧ Sat (observe (extend c X)) (fun _ => True) ∧
    observe (extend f X) (some (v,h))
  constructor
  · rintro ⟨F,B,test⟩
    have forced {w} (m : row A w) : row F w := by
      obtain ⟨Y,p,⟨s,u,_⟩,k⟩ := m
      obtain ⟨y,h⟩ := s.live
      obtain ⟨_,e,t,_⟩ := (test Y p y).mp ⟨s,u,lower_atRow.mpr h⟩
      exact upper_atom.mp t ((e.mem w).mp k)
    intro _ X p y hit
    obtain ⟨r,e,_,h⟩ := (test X p y).mp hit
    obtain ⟨w,u,k⟩ := lower_upper_atom.mp h
    obtain ⟨s,d,_⟩ := hit
    refine ⟨⟨r,e,upper_atom.mpr fun v n => ⟨X,p,⟨s,d,trivial⟩,(e.mem v).mpr n⟩⟩,
      w,(e.mem w).mpr u,?_⟩
    rintro Y q ⟨l,j,b⟩ g
    exact (test Y q y).mpr ⟨l,j,upper_atom.mpr fun _ v => forced (upper_atom.mp b v),
      lower_upper_atom.mpr ⟨w,(j.mem w).mp g,k⟩⟩
  · intro h
    let B := fun y v u => ∀ Y, S Y →
      Sat (observe (extend f Y)) (Upper (Atom A)) → observe (extend f Y) (some (v,u)) →
        Sat (observe (extend c Y)) (Lower (AtRow y))
    refine ⟨A,B,?_⟩
    intro X p y
    constructor
    · intro hit
      obtain ⟨⟨r,e,t⟩,w,k,d⟩ := h X p y hit
      exact ⟨r,e,t,lower_upper_atom.mpr ⟨w,(e.mem w).mp k,d⟩⟩
    · rintro ⟨r,e,t,u⟩
      obtain ⟨w,k,d⟩ := lower_upper_atom.mp u
      exact d X p ⟨r,e,t⟩ ((e.mem w).mpr k)

end
end CSL
