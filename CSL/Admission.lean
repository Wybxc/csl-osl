import CSL.Saturation
import CSL.ContractTests

/-! Testing a particular public contract as a candidate intermediate.
For a fusion-closed entrance and an upper atom at the boundary it
suffices to reproduce each single call, including collective progress. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {φ : Value Loc → HProp Loc}
  {f k : Comp Loc} {P Q : Ctx Loc}

theorem triple_from_upper_iff (closed : Fusion Q ⊢ᶜ Q) :
    Triple (Upper (Atom φ)) k Q ↔ ∀ x, row φ x → ∀ a, Sat (k x a) Q := by
  constructor
  · intro t x m a
    exact t.test a x (upper_atom.mpr (by rintro _ rfl; exact m))
  · rintro calls X ⟨r,h,p⟩
    let I := {i : Allocator Loc × Row Loc // X i.1 (some i.2)}
    obtain ⟨x,m⟩ := r.live
    obtain ⟨a,u⟩ := origin h m
    letI : Nonempty I := ⟨⟨(a,x),u⟩⟩
    obtain ⟨s,t⟩ := Classical.axiomOfChoice (fun i : I =>
      calls i.val.2 (upper_atom.mp p (seen h i.property)) i.val.1)
    refine ⟨Group.merge s,sees_extend h ?_ ?_,closed ⟨I,inferInstance,s,rfl,fun i => (t i).2⟩⟩
    · intro b y e
      exact (t ⟨(b,y),e⟩).1.safe
    · intro z
      constructor
      · rintro ⟨i,v⟩
        exact ⟨_,_,i.property,((t i).1.mem z).mpr v⟩
      · rintro ⟨b,y,e,d⟩
        exact ⟨⟨(b,y),e⟩,((t ⟨(b,y),e⟩).1.mem z).mp d⟩

/-- All postconditions are preserved, even those not closed under
unions. Closure is required only of the original entrance. -/
theorem transfer_upper_iff (closed : Fusion P ⊢ᶜ P) :
    (∀ Q, Triple P f Q → Triple (Upper (Atom φ)) k Q) ↔
    (Triple P f (fun _ => True) →
      ∀ x, row φ x → ∀ a, Sat (k x a) (Reach P f)) := by
  have reach := triple_from_upper_iff (φ := φ) (k := k) (reach_fusion (f := f) closed)
  constructor
  · intro all ok
    exact reach.mp (all _ (triple_iff_reach.mpr ⟨ok,fun _ h => h⟩))
  · intro h Q t
    exact (reach.mpr (h (triple_iff_reach.mp t).1)).weaken (reach_le t)

theorem fusion_upper_atom (φ : Value Loc → HProp Loc) :
    Fusion (Upper (Atom φ)) = Upper (Atom φ) := by
  funext r; apply propext
  refine ⟨?_,fun h => into_fusion _ h⟩
  rintro ⟨I,ne,s,rfl,p⟩
  apply upper_atom.mpr
  rintro x ⟨i,h⟩
  exact upper_atom.mp (p i) h

/-- A useful sufficient form. Reproduce each candidate call as an
individual allowed input of the original computation. -/
theorem Triple.admit_upper (t : Triple P f Q) (closed : Fusion P ⊢ᶜ P)
    (calls : ∀ x, row φ x → ∀ a,
      ∃ y b, P (Group.one y) ∧ f y b = k x a) :
    Triple (Upper (Atom φ)) k Q := by
  refine (transfer_upper_iff closed).mpr ?_ Q t
  intro ok x m a
  obtain ⟨y,b,p,e⟩ := calls x m a
  rw [← e]
  exact (show Triple P f (Reach P f) from
    triple_iff_reach.mpr ⟨ok,fun _ u => u⟩).test b _ p

/-- An upper atom is the strongest public contract exactly when every
allowed row can be the entire output of some admissible execution group.
Input fusion is enough. No closure is required of a client postcondition. -/
theorem reach_upper_iff {P : Ctx Loc} {c : Comp Loc} {φ : Value Loc → HProp Loc}
    (t : Triple P c (Upper (Atom φ))) (closed : Fusion P ⊢ᶜ P) :
    Reach P c = Upper (Atom φ) ↔ ∀ y, row φ y → Reach P c (Group.one y) := by
  constructor
  · rintro e y m; rw [e]; exact upper_atom.mpr (by rintro _ rfl; exact m)
  · intro one
    funext r; apply propext
    refine ⟨fun h => reach_le t h,?_⟩
    intro h
    let I := {y // r.has y}
    obtain ⟨x,m⟩ := r.live
    letI : Nonempty I := ⟨⟨x,m⟩⟩
    apply reach_fusion closed
    refine ⟨I,inferInstance,fun i => Group.one i.val,?_,fun i => one _ (upper_atom.mp h i.property)⟩
    apply Group.ext; intro y
    exact ⟨fun u => ⟨⟨y,u⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.property⟩

/-- When both endpoints are singletons, any nonempty contributing
policy realizes the complete desired outcome by itself. -/
theorem reach_point_iff {c : Comp Loc} {x y : Row Loc} :
    Reach (AtRow x) c (Group.one y) ↔ ∃ a, ∀ z, c x a z ↔ z = some y := by
  constructor
  · rintro ⟨X,⟨r,m,h⟩,u⟩
    obtain ⟨a,w,p,t⟩ := (exit_iff u y).mp rfl
    have e : w = x := (h w).mp (seen m p)
    subst w
    refine ⟨a,?_⟩
    rintro (_|z)
    · exact iff_of_false (step_safe u p) (by simp)
    · exact ⟨fun g => congrArg some (show z = y from (exit_iff u z).mpr ⟨a,x,p,g⟩),
        fun e => e.symm ▸ t⟩
  · rintro ⟨a,b⟩
    have m := fixed_sees a (Group.one x)
    refine ⟨_,⟨_,m,fun _ => Iff.rfl⟩,sees_extend m ?_ ?_⟩
    · rintro _ _ ⟨rfl,w,rfl,e⟩ bad
      cases Option.some.inj e
      cases (b _).mp bad
    · intro z
      constructor
      · rintro rfl; exact ⟨_,_,⟨rfl,x,rfl,rfl⟩,(b _).mpr rfl⟩
      · rintro ⟨_,_,⟨rfl,w,rfl,e⟩,p⟩
        cases Option.some.inj e; exact Option.some.inj ((b _).mp p)

end
end CSL
