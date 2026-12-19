import CSL.ProbeBasis
import CSL.UpperCut
import CSL.SameInput

/-! Choosing an ordinary replacement test from a public contract.
Only the postcondition of the selected test depends on all the
reference outputs. The selection needs much less information. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P M Q : Ctx Loc} {f c : Comp Loc}

/-- The identity branch supplies progress. This ordinary contract
only asks for safety of the other branch. -/
theorem safety_at (x : Row Loc) (c : Comp Loc) :
    Triple (AtRow x) (either c (CSL.ret id)) (fun _ => True) ↔
      ∀ a, ¬ c x a none := by
  constructor
  · intro t a
    have u := (safe_alternative (fixed_sees a (Group.one x)) c).mp
      (t _ ⟨_,fixed_sees ..,fun _ => Iff.rfl⟩)
    rw [observe_fixed_one] at u
    exact u
  · rintro h X ⟨r,m,d⟩
    rw [(atRow_iff ..).mp d] at m
    apply (safe_alternative m c).mpr
    apply safe_extend m
    intro a y t
    have e : y = x := seen m t
    rw [e]; exact h a

/-- Safety of a client on all actual exits can be read by one upper
atom on the producer alone. The converse uses construction of both
programs. The safety test does not assert progress of the client. -/
theorem safety_by_upper (p : Prog f) (d : Prog c) (ok : Triple P f (fun _ => True)) :
    Triple P f (Upper (Atom (fun v h =>
      Triple (AtRow (v,h)) (either c (CSL.ret id)) (fun _ => True)))) ↔
    ∀ X, Sat (observe X) P → ¬ observe (extend c (extend f X)) none := by
  constructor
  · intro t X h
    obtain ⟨_,m,b⟩ := t X h
    apply safe_extend m
    intro a y v
    exact (safety_at y c).mp (upper_atom.mp b (seen m v)) a
  · rintro t X ⟨r,h,m⟩
    obtain ⟨s,v,_⟩ := ok.run h m
    refine ⟨s,v,upper_atom.mpr ?_⟩
    intro y out
    apply (safety_at y c).mpr
    intro a bad
    obtain ⟨b,x,i,g⟩ := (exit_iff v y).mp out
    have hit : extend f (spread r) .allFree (some y) :=
      step.mpr ⟨x,⟨x,seen h i,rfl⟩,p.allFree g⟩
    exact t _ ⟨r,spread_sees r,m⟩
      ⟨.allFree,(Outcome.fault ..).mpr (.inr ⟨y,hit,d.allFree bad⟩)⟩

namespace HeapLang

/-- One public client per ordinary interface M works uniformly for
every supplier of M and every public body safe on M. Only the
postcondition of the test depends on the supplier and entrance. -/
theorem client_for (M : Ctx Loc) :
    ∃ b : Var → Expr Loc, Triple M (fromInput b) (fun _ => True) ∧
      ∀ (P : Ctx Loc) f, Triple P f M →
        let R := Reach P (f ;; fromInput b)
        Triple P (f ;; fromInput b) R ∧
        ∀ (P' : Ctx Loc) g, Triple P' (g ;; fromInput b) R ↔
          ∀ (k : Var → Expr Loc), Triple M (either (fromInput k) (CSL.ret id)) (fun _ => True) →
            ∀ Q, Triple P (f ;; fromInput k) Q → Triple P' (g ;; fromInput k) Q := by
  let S := fun X => Sat (observe X) M
  have legal : ∀ X, S X → ∃ r, Sees X r := by
    rintro X ⟨r,h,_⟩; exact ⟨r,h⟩
  obtain ⟨b,valid,detect⟩ := one_survey legal
  have test : Triple M (fromInput b) (fun _ => True) := valid
  refine ⟨b,test,?_⟩
  intro P f supplier R
  have reference : Triple P (f ;; fromInput b) R := triple_iff_reach.mpr ⟨supplier.bind test,fun _ m => m⟩
  refine ⟨reference,?_⟩
  intro P' g
  constructor
  · intro check k safe Q t Y z
    obtain ⟨s,v,Z,q,w⟩ := check Y z
    rw [extend_seq] at v w ⊢
    have e : observe (extend (fromInput b) (extend f Z)) =
        observe (extend (fromInput b) (extend g Y)) := by
      funext x; apply propext
      cases x with
      | none => exact iff_of_false w.safe v.safe
      | some x => exact (w.mem x).trans (v.mem x).symm
    have agree := detect _ (supplier Z q) _ e k (by
      intro X p; obtain ⟨_,h⟩ := legal X p
      exact (safe_alternative h _).mp (safe X p))
    rw [← agree,← extend_seq]
    exact t Z q
  · intro all
    apply all b _ R reference
    intro X p
    obtain ⟨_,h⟩ := legal X p
    obtain ⟨_,m,_⟩ := test X p
    exact (safe_alternative h _).mpr m.safe


/-- The largest visible interface on which every client with a valid
composite contract is safe. Its definition only uses a fixed countable
list of upper questions on the producer. It need not predict any
particular positive reachability fact. -/
theorem largest_interface (Loc : Type) [InfiniteLoc Loc] :
    ∃ W : Nat → Value Loc → HProp Loc, ∀ P f, Prog f → Triple P f (fun _ => True) →
      let M := fun r => ∀ i, Triple P f (Upper (Atom (W i))) → Upper (Atom (W i)) r
      Triple P f M ∧ ∀ A : Ctx Loc, (A ⊢ᶜ M) ↔
        ∀ k : Var → Expr Loc, Triple P (f ;; fromInput k) (fun _ => True) →
          Triple A (either (fromInput k) (CSL.ret id)) (fun _ => True) := by
  obtain ⟨u,basis⟩ := unary_basis Loc
  let W := fun i v h => Triple (AtRow (v,h))
    (either (fromInput (u i)) (CSL.ret id)) (fun _ => True)
  refine ⟨W,?_⟩
  intro P f p ok M
  constructor
  · intro X h
    obtain ⟨r,m,_⟩ := ok X h
    exact ⟨r,m,fun i t => (sat_iff m _).mp (t X h)⟩
  intro A
  constructor
  · intro incl k t
    rintro X ⟨r,h,a⟩
    apply (safe_alternative h _).mpr
    intro bad
    obtain ⟨i,below,fault⟩ := (lift_basis (basis k) X h.safe none).mp bad
    have good : Triple P f (Upper (Atom (W i))) := by
      apply (safety_by_upper p (fromInput_prog (u i)) ok).mpr
      intro Z m e
      obtain ⟨_,legal,_⟩ := ok Z m
      obtain ⟨_,valid,_⟩ := t Z m
      rw [extend_seq] at valid
      exact valid.safe ((lift_basis (basis k) (extend f Z) legal.safe none).mpr ⟨i,below,e⟩)
    have bound := upper_atom.mp (incl a i good)
    apply safe_extend (c := fromInput (u i)) h _ fault
    intro b x e
    exact (safety_at x _).mp (bound (seen h e)) b
  · intro allow r a i valid
    have possible := (safety_by_upper p (fromInput_prog (u i)) ok).mp valid
    let alt := fun x => choose (u i x) (var x)
    have code : fromInput alt = either (fromInput (u i)) (CSL.ret id) :=
      fromInput_choose _ var
    have t : Triple P (f ;; fromInput alt) (fun _ => True) := by
      intro X h; obtain ⟨_,m,_⟩ := ok X h
      rw [extend_seq,code]
      exact (safe_alternative m _).mpr (possible X h)
    have bound := (safe_alternative (spread_sees r) _).mp
      (allow alt t _ ⟨_,spread_sees r,a⟩)
    rw [code] at bound
    apply upper_atom.mpr
    intro y m
    apply (safety_at y (fromInput (u i))).mpr
    intro b bad
    apply bound
    exact ⟨b,(Outcome.fault ..).mpr (.inr
      ⟨y,⟨y,m,rfl⟩,(either_eval ..).mpr (.inl bad)⟩)⟩


/-- Two rounds. Ask the fixed upper questions about the reference
supplier. Use just their answer set to select one client. Its entire
ordinary theory can equivalently be replaced by the strongest
postcondition of the reference composition. -/
theorem adaptive_clients (Loc : Type) [InfiniteLoc Loc] :
    ∃ (W : Nat → Value Loc → HProp Loc) (b : (Nat → Prop) → Var → Expr Loc),
      ∀ P f, Prog f → Triple P f (fun _ => True) →
      let t := fromInput (b (fun i => Triple P f (Upper (Atom (W i)))))
      let R := Reach P (f ;; t)
      Triple P (f ;; t) R ∧ ∀ (P' : Ctx Loc) g,
        (Triple P' (g ;; t) R ↔ ∀ Q, Triple P (f ;; t) Q → Triple P' (g ;; t) Q) ∧
        (Triple P' (g ;; t) R ↔ ∀ (k : Var → Expr Loc) Q,
          Triple P (f ;; fromInput k) Q → Triple P' (g ;; fromInput k) Q) := by
  obtain ⟨W,largest⟩ := largest_interface Loc
  let A := fun (D : Nat → Prop) (r : Cap Loc) => ∀ i, D i → Upper (Atom (W i)) r
  obtain ⟨b,works⟩ := Classical.axiomOfChoice (fun D => client_for (A D))
  refine ⟨W,b,?_⟩
  intro P f p ok t R
  let D := fun i => Triple P f (Upper (Atom (W i)))
  obtain ⟨supplied,character⟩ := largest P f p ok
  have allow := (character (A D)).mp (fun _ m => m)
  obtain ⟨reference,replay⟩ := (works D).2 P f supplied
  refine ⟨reference,?_⟩
  intro P' g
  refine ⟨⟨fun h Q u => h.weaken (reach_le u),fun h => h R reference⟩,
    ⟨?_,fun all => all (b D) R reference⟩⟩
  intro h k Q u
  exact (replay P' g).mp h k (allow k (u.weaken (fun _ _ => trivial))) Q u

/-- Without adaptation a power-set-indexed family works at all
entrances and needs no progress assumption on the replacement. -/
theorem uniform_clients (Loc : Type) [InfiniteLoc Loc] :
    ∃ b : (Nat → Prop) → Var → Expr Loc, ∀ (P : Ctx Loc) f, Prog f →
      Triple P f (fun _ => True) → ∀ (P' : Ctx Loc) g,
      ((∀ D Q, Triple P (f ;; fromInput (b D)) Q → Triple P' (g ;; fromInput (b D)) Q) ↔
       ∀ (k : Var → Expr Loc) Q,
         Triple P (f ;; fromInput k) Q → Triple P' (g ;; fromInput k) Q) := by
  obtain ⟨W,b,select⟩ := adaptive_clients Loc
  refine ⟨b,?_⟩
  intro P f p ok P' g
  obtain ⟨_,e⟩ := select P f p ok
  exact ⟨fun h => (e P' g).2.mp ((e P' g).1.mpr (h _)),fun h D => h (b D)⟩

end HeapLang
end
end CSL
