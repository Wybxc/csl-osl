import CSL.Bind
import CSL.HeapSyntax

/-! Permit empty fibers using only ordinary triples on programs.
The extra branch and its removal are used in a proof of a contract.
The implementation itself does not have to signal nontermination. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P M Q : Ctx Loc} {f g : Comp Loc}
open HeapLang
attribute [local instance] Cap.nonempty_values

namespace Bind

/-- Encode successful results injectively and add a distinct return.
The fallback is always present, even when the original program returns. -/
def withFallback (c : Comp Loc) : Comp Loc :=
  either (constVal .unit) (c ;; ret (Value.pair .unit))

def unpack : Comp Loc :=
  fromInput fun z => [heap| if: z = #() then {diverge} else Snd z]

theorem fallback_prog (h : Prog g) : Prog (withFallback g) :=
  (Prog.constVal _).either (h.seq (.ret _))

theorem unpack_prog : Prog (unpack (Loc := Loc)) := fromInput_prog _

/-- The construction is expressible by the public interface on any
unary library. It does not eliminate runtime values in the host. -/
theorem fallback_code (k : Var → Expr Loc) :
    fromInput (fun x => HeapLang.choose [heap| #()] [heap| (#(), {k x})]) =
      withFallback (fromInput k) := by
  funext x a z
  unfold fromInput input
  simp only [HeapLang.choose,choices,unit,pair,Raw.choices,withFallback,either,choice,Raw.binary,
    Raw.let_val]
  apply propext
  apply exists_congr
  intro b; cases b <;> rfl

theorem unpack_eval (x : Row Loc) (a : Allocator Loc) (z) :
    unpack x a z ↔
      match x.1 with
      | .unit => False
      | .pair _ v => z = some (v,x.2)
      | _ => z = none := by
  change (Raw.ifThenElse (Raw.equal (Raw.val x.1) (Raw.val .unit)) Raw.diverge
    (Raw.project false (Raw.val x.1))).run x a z ↔ _
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  cases x.1 <;> simp [Raw.project] <;> first | rfl | exact fun h => h

theorem unpack_blind : Blind (unpack (Loc := Loc)) := by
  intro x a b; funext z; apply propext; rw [unpack_eval,unpack_eval]

theorem fallback_eval (g : Comp Loc) (x : Row Loc) (a : Allocator Loc) (z) :
    withFallback g x a z ↔
      z = some (.unit,x.2) ∨ (z = none ∧ g x a none) ∨
        ∃ y, g x a (some y) ∧ z = some (.pair .unit y.1,y.2) := by
  rw [withFallback,either_eval,seq,extend_apply,Outcome.bind_mem]
  rfl

/-- A pointwise identity of complete outcomes, including a possible
fault alongside a normal result, and the wholly empty outcome. -/
theorem restore (g : Comp Loc) : (withFallback g ;; unpack) = g := by
  funext x a z
  apply propext
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨rfl,bad⟩|⟨y,h,b⟩)
    · simpa [fallback_eval] using bad
    · rcases (fallback_eval ..).mp h with e|⟨e,_⟩|⟨w,k,e⟩
      · cases Option.some.inj e
        exact False.elim ((unpack_eval ..).mp b)
      · contradiction
      · cases Option.some.inj e
        have u : z = some w := (unpack_eval ..).mp b
        exact u.symm ▸ k
  · intro h
    cases z with
    | none => exact .inl ⟨rfl,(fallback_eval ..).mpr (.inr (.inl ⟨rfl,h⟩))⟩
    | some y => exact .inr ⟨_,(fallback_eval ..).mpr (.inr (.inr ⟨y,h,rfl⟩)),
        (unpack_eval ..).mpr rfl⟩

theorem fixed_fallback (v : Value Loc) (g : Comp Loc) :
    (constVal v ;; withFallback g) = withFallback (constVal v ;; g) := by
  funext x a z
  have set (c : Comp Loc) : (constVal v ;; c) x = c (v,x.2) := by
    change (pure (v,x.2) >>= c) = _
    rw [pure_bind]
  apply propext
  rw [set,fallback_eval,fallback_eval,set]

private theorem active_valid {r : Cap Loc}
    (t : Triple (Atom (Function.curry r.has)) (withFallback g) M)
    (v : Value Loc) :
    Triple (UnitAtom fun h => r.has (v,h)) (constVal v ;; withFallback g) (fun _ => True) := by
  apply (Triple.fixed_arg _ _).mpr
  have lo : Triple (fun _ => True) (constVal (Value.unit : Value Loc)) (fun _ => True) :=
    Triple.ret _ (fun _ _ => trivial)
  have sub : Below (constVal .unit) (withFallback g) :=
    fun _ _ _ u => (either_eval ..).mpr (.inl u)
  apply (t.bounds_of_below lo (Below.refl _) sub).consequence _ (fun _ _ => trivial)
  intro s h
  refine ⟨⟨r,?_,fun _ => Iff.rfl⟩,s,Group.incl_refl _,trivial⟩
  rintro ⟨w,u⟩ m
  obtain ⟨e,a⟩ := (h _).mp m
  change w = v at e
  exact e.symm ▸ a

/-- The fallback removes *only* the individual progress obligation.
The last triple checks joint progress and the entire final assertion,
after discarding all artificial exits. -/
theorem fibers_iff (r : Cap Loc) :
    Triple (Atom (Function.curry r.has)) g Q ↔
    ∃ B : {v : Value Loc // ∃ h, r.has (v,h)} → Ctx Loc,
      (∀ j, Triple (UnitAtom fun h => r.has (j.val,h))
        (withFallback (constVal j.val ;; g)) (B j)) ∧
      Triple (SumOf B) unpack Q := by
  constructor
  · intro t
    rw [← restore g] at t
    obtain ⟨M,u,v⟩ := t.cut_of_blind unpack_blind
    obtain ⟨B,b,m⟩ := (fixed_fibers_iff r).mpr ⟨u,fun j => active_valid u j.val⟩
    refine ⟨B,fun j => ?_,v.strengthen m⟩
    rw [← fixed_fallback]; exact b j
  · rintro ⟨B,b,u⟩
    have mid : Triple (Atom (Function.curry r.has)) (withFallback g) (SumOf B) := by
      refine ((fixed_fibers_iff r).mp ⟨B,fun j => ?_,fun _ h => h⟩).1
      rw [fixed_fallback]; exact b j
    rw [← restore g]
    exact mid.bind u

/-- Necessary and sufficient for a *public cut*, not for a bare
composite triple. B may depend on the whole intermediate group. -/
theorem cut_iff_fixed :
    HasCut P f g Q ↔
    ∃ M : Ctx Loc, Triple P f M ∧ ∀ r, M r →
      ∃ B : {v : Value Loc // ∃ h, r.has (v,h)} → Ctx Loc,
        (∀ j, Triple (UnitAtom fun h => r.has (j.val,h))
          (withFallback (constVal j.val ;; g)) (B j)) ∧
        Triple (SumOf B) unpack Q := by
  constructor
  · rintro ⟨M,t,u⟩
    exact ⟨M,t,fun r h => (fibers_iff r).mp (Triple.on_groups.mp u r h)⟩
  · rintro ⟨M,t,h⟩
    exact ⟨M,t,Triple.on_groups.mpr fun r m => (fibers_iff r).mpr (h r m)⟩

/-- The theory of the wrapped fixed calls determines the theory of
the unwrapped open computation on arbitrary input groups. -/
theorem transfer {k : Comp Loc}
    (replace : ∀ v F D, Triple (UnitAtom F) (withFallback (constVal v ;; g)) D →
      Triple (UnitAtom F) (withFallback (constVal v ;; k)) D)
    (t : Triple P g Q) : Triple P k Q := by
  apply Triple.on_groups.mpr
  intro r h
  obtain ⟨B,b,u⟩ := (fibers_iff r).mp (Triple.on_groups.mp t r h)
  exact (fibers_iff r).mpr ⟨B,fun j => replace _ _ _ (b j),u⟩

/-- Direct use on a specified cover, without first exposing a general
intermediate assertion. The last triple sees every contribution. -/
theorem via_fallback {I : Type} [Nonempty I] {B : I → Ctx Loc}
    (v : I → Value Loc) (F : I → HProp Loc)
    (first : Triple P f (SumOf fun i => Atom fun w h => w = v i ∧ F i h))
    (body : ∀ i, Triple (UnitAtom (F i)) (withFallback (constVal (v i) ;; g)) (B i))
    (finish : Triple (SumOf B) unpack Q) : Triple P (f ;; g) Q := by
  rw [← restore g,← seq_assoc]
  refine (Triple.bind_fixed v F first (D := B) ?_ (fun _ h => h)).bind finish
  intro i; rw [fixed_fallback]; exact body i

end Bind
end
end CSL
