import CSL.Future
import CSL.Scope
import CSL.Lift
import CSL.PublicCut
import CSL.BatchCases

/-! The distinction between execution summaries and public cuts is
strict already for first-order programs. Nothing need inspect a policy. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {K : Comp Loc → Prop}

/-- At a given input group, placing all rows at the most permissive
policy or repeating them at every policy has exactly the same complete
visible outcome after every generated suffix. -/
theorem Prog.spread_fixed {c : Comp Loc} (t : Prog c) (r : Cap Loc) :
    observe (extend c (spread r)) = observe (extend c (fixed .allFree r)) := by
  funext z
  apply propext
  simp only [observe,extend_apply,Outcome.bind_mem]
  constructor
  · rintro ⟨a,⟨_,_,_,e⟩|⟨x,⟨y,h,e⟩,u⟩⟩
    · cases e
    · exact ⟨.allFree,.inr ⟨x,⟨rfl,y,h,e⟩,t.allFree u⟩⟩
  · rintro ⟨a,⟨_,_,_,_,e⟩|⟨x,⟨_,y,h,e⟩,u⟩⟩
    · cases e
    · exact ⟨a,.inr ⟨x,⟨y,h,e⟩,u⟩⟩

open Requery

/-- All three inputs are legal and have the same public projection.
Only two of them agree on all future observations. This works both
for the public language and the larger class used for locality. -/
theorem future_strict (gen : ∀ k, K k → Prog k) (test : K compareAgain) :
    ∃ (r : Cap Loc) (X Y Z : Collect Loc), Sees X r ∧ Sees Y r ∧ Sees Z r ∧
      X ≠ Y ∧ future K X = future K Y ∧ future K Y ≠ future K Z := by
  refine ⟨bothFlags,spread _,fixed .allFree _,mismatched,spread_sees _,
    fixed_sees _ _,same_visible_input,?_,?_,?_⟩
  · intro e
    obtain ⟨p,_⟩ := InfiniteLoc.fresh (Loc := Loc) []
    obtain ⟨q,h⟩ := InfiniteLoc.fresh [p]
    have a : spread (bothFlags (Loc := Loc)) (prefer (fun _ => p)) (some (flagRow false)) :=
      ⟨_,⟨false,rfl⟩,rfl⟩
    rw [e] at a
    have m : (prefer (fun _ => p)).offers Heap.emp q := by rw [a.1]; rfl
    have ne : q ≠ p := by simpa using h
    exact ne ((prefer_free (by rfl) _).mp m)
  · funext k z
    simp only [future,(gen _ k.property).spread_fixed]
  · intro e
    have obs := future_observe e test (Lower (AtRow (flagRow true)))
    rw [sat_iff (uniform_exact .allFree),sat_iff mismatched_exact] at obs
    have u := lower_atRow.mp (obs.mp (lower_atRow.mpr ⟨true,rfl⟩))
    have bad : flagRow (Loc := Loc) true = flagRow false := u
    simp [flagRow] at bad

namespace HeapLang

/-- Only public unary bodies are used as tests in this instantiation. -/
theorem public_future :
    let K := fun c : Comp Loc => ∃ k : Var → Expr Loc, c = fromInput k
    K (CSL.ret id) ∧ (∀ f g, K f → K g → K (f ;; g)) ∧
    (∀ f, K f → K (either f (CSL.ret id))) ∧
    ∃ (r : Cap Loc) (X Y Z : Collect Loc), Sees X r ∧ Sees Y r ∧ Sees Z r ∧
      X ≠ Y ∧ future K X = future K Y ∧ future K Y ≠ future K Z := by
  intro K
  refine ⟨⟨var,rfl⟩,?_,?_,?_⟩
  · rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨fun x => invoke g (f x), (fromInput_invoke ..).symm⟩
  · rintro _ ⟨f,rfl⟩
    refine ⟨fun x => choose (f x) (var x),?_⟩
    funext x a z
    apply propext; apply exists_congr; intro i; cases i <;> rfl
  · exact future_strict (by rintro _ ⟨k,rfl⟩; exact fromInput_prog k)
      ⟨fun x => [heap| {probe} = x],rfl⟩

end HeapLang

/-- Sequential execution can prove more than composing just the
weakest public preconditions. The prefix is itself policy blind. -/
theorem wp_bind_strict :
    ∃ (f g : Comp Loc) (Q : Ctx Loc), Blind f ∧ Prog f ∧ Prog g ∧
      ¬ (wp (f ;; g) Q ⊢ᶜ wp f (wp g Q)) := by
  obtain ⟨b,t,no⟩ := choice_no_cut (Loc := Loc)
  refine ⟨_,_,Lower (AtRow (flagRow true)),b,HeapLang.fromInput_prog _,compare_prog,?_⟩
  intro e
  exact no (cut_iff_wp.mpr (triple_iff_wp.mpr fun _ m => e (triple_iff_wp.mp t m)))

/-- With only policy-insensitive continuations, the endpoint group is
already an exact minimal representation on legal states. -/
theorem future_blind_iff {X Y : Collect Loc} {r s : Cap Loc}
    (h : Sees X r) (k : Sees Y s) :
    future Blind X = future Blind Y ↔ r = s := by
  constructor
  · exact future_visible (fun _ _ _ => rfl) h k
  · rintro rfl
    funext c z
    unfold future
    rw [c.property.obs h k]

/-- With arbitrary semantic continuations the full indexed family
is needed on legal states. This is not a claim about program syntax. -/
theorem future_all_legal {X Y : Collect Loc} {r s : Cap Loc}
    (h : Sees X r) (_ : Sees Y s) :
    future (fun _ => True) X = future (fun _ => True) Y ↔ X = Y :=
  future_all_iff.trans ⟨fun z => z.resolve_right (fun e => h.safe e.1),Or.inl⟩

end
end CSL
