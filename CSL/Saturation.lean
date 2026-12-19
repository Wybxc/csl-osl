import CSL.PublicCut
import CSL.Future

/-! A contract describes a set of possible indexed executions.
Universal validity on the set is a different observation from the result
of a particular execution. This file gives the coarsest representation
for the former task. No extra coordinates enter an ordinary assertion. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {K : Comp Loc → Prop}
  {S T : Collect Loc → Prop} {X Y : Collect Loc} {f k : Comp Loc} {P M Q : Ctx Loc}

/-- Largest set of states satisfying every ordinary postcondition
guaranteed from S by every allowed continuation. -/
def saturate (K : Comp Loc → Prop) (S : Collect Loc → Prop) (Y : Collect Loc) : Prop :=
  ∀ k, K k → ∀ Q, (∀ X, S X → Sat (observe (extend k X)) Q) →
    Sat (observe (extend k Y)) Q

theorem mem_saturate (h : S X) : saturate K S X := fun _ _ _ t => t _ h

theorem saturate_mono (h : ∀ X, S X → T X) (m : saturate K S X) : saturate K T X :=
  fun k u Q t => m k u Q (fun Y p => t Y (h Y p))

theorem saturate_idem : saturate K (saturate K S) = saturate K S := by
  funext Y
  exact propext ⟨fun h k u Q t => h k u Q (fun _ m => m k u Q t),mem_saturate⟩

/-- An invalid execution for k leaves no common postcondition for k.
Otherwise each candidate result must occur on an actual member.
The member may depend on k. -/
theorem saturate_iff :
    saturate K S Y ↔ ∀ k, K k →
      (∀ X, S X → Sat (observe (extend k X)) (fun _ => True)) →
      ∃ X, S X ∧ observe (extend k X) = observe (extend k Y) := by
  constructor
  · intro h k u ok
    let Q : Ctx Loc := fun s => ∃ X, S X ∧ Sees (extend k X) s
    have all (X) (p : S X) : Sat (observe (extend k X)) Q := by
      obtain ⟨s,e,_⟩ := ok X p
      exact ⟨s,e,X,p,e⟩
    obtain ⟨s,a,X,p,b⟩ := h k u Q all
    refine ⟨X,p,?_⟩
    funext z; apply propext
    cases z with
    | none => exact iff_of_false b.safe a.safe
    | some z => exact (b.mem z).trans (a.mem z).symm
  · intro replay k u Q t
    obtain ⟨X,p,e⟩ := replay k u (by
      intro X p
      obtain ⟨s,m,_⟩ := t X p
      exact ⟨s,m,trivial⟩)
    rw [← e]; exact t X p

theorem saturate_eq_iff :
    saturate K S = saturate K T ↔ ∀ k, K k → ∀ Q,
      (∀ X, S X → Sat (observe (extend k X)) Q) ↔
      (∀ X, T X → Sat (observe (extend k X)) Q) := by
  constructor
  · intro e k u Q
    exact ⟨fun h _ p => ((e.symm ▸ mem_saturate p) : saturate K S _) k u Q h,
      fun h _ p => ((e ▸ mem_saturate p) : saturate K T _) k u Q h⟩
  · intro h
    funext Y; apply propext
    exact ⟨fun m k u Q t => m k u Q ((h k u Q).mpr t),
      fun m k u Q t => m k u Q ((h k u Q).mp t)⟩

/-- The summary suffices to run another command. One can saturate at
each intermediate step or wait until the end. -/
theorem saturate_step (closed : ∀ {g k}, K g → K k → K (g ;; k)) (t : K f) :
    saturate K (fun Y => ∃ X, saturate K S X ∧ extend f X = Y) =
    saturate K (fun Y => ∃ X, S X ∧ extend f X = Y) := by
  apply saturate_eq_iff.mpr
  intro k u Q
  constructor
  · rintro h _ ⟨X,p,rfl⟩
    exact h _ ⟨X,mem_saturate p,rfl⟩
  · rintro h _ ⟨X,p,rfl⟩
    rw [← extend_seq]
    apply p _ (closed t u)
    intro Y m
    rw [extend_seq]
    exact h _ ⟨Y,m,rfl⟩

theorem saturate_read (identity : K (CSL.ret id)) :
    (∀ X, saturate K S X → Sat (observe X) Q) ↔ ∀ X, S X → Sat (observe X) Q := by
  have e (X : Collect Loc) : extend (CSL.ret id) X = X := by
    change (X >>= pure) = X
    rw [bind_pure]
  refine ⟨fun h _ p => h _ (mem_saturate p),?_⟩
  intro t X m
  rw [← e X]
  apply m _ identity
  intro Y p
  rw [e]; exact t Y p

/-- Every encoding supporting ordinary universal observations and
execution determines this summary, on its represented inputs. -/
theorem saturate_minimal {A : Type} (encode : (Collect Loc → Prop) → A)
    (read : ∀ {U V}, encode U = encode V → ∀ Q,
      (∀ X, U X → Sat (observe X) Q) ↔ (∀ X, V X → Sat (observe X) Q))
    (next : ∀ {U V}, encode U = encode V → ∀ k, K k →
      encode (fun Y => ∃ X, U X ∧ extend k X = Y) =
        encode (fun Y => ∃ X, V X ∧ extend k X = Y))
    (e : encode S = encode T) : saturate K S = saturate K T := by
  apply saturate_eq_iff.mpr
  intro k u Q
  have step := read (next e k u) Q
  constructor
  · intro h X p
    apply step.mp _ _ ⟨X,p,rfl⟩
    rintro _ ⟨Y,m,rfl⟩
    exact h Y m
  · intro h X p
    apply step.mpr _ _ ⟨X,p,rfl⟩
    rintro _ ⟨Y,m,rfl⟩
    exact h Y m

/-- Taking the union of sets of possible executions expresses alternative
entrances. It does not merge two indexed inputs into one execution. -/
theorem saturate_union {I : Type} (K : Comp Loc → Prop) (U : I → Collect Loc → Prop) :
    saturate K (fun X => ∃ i, saturate K (U i) X) = saturate K (fun X => ∃ i, U i X) := by
  apply saturate_eq_iff.mpr
  intro k u Q
  constructor
  · rintro h X ⟨i,p⟩
    exact h X ⟨i,mem_saturate p⟩
  · rintro h X ⟨i,p⟩
    exact p k u _ (fun Y m => h Y ⟨i,m⟩)

theorem future_mem_saturate (m : S X) (e : future K X = future K Y) :
    saturate K S Y := fun _ u Q t => (future_observe e u Q).mp (t X m)

/-- Fix one producer and one entrance contract. A visible middle assertion
retains all valid contracts just when its policy placements lie in this
saturation. No liveness premise is needed for an invalid composite. -/
theorem middle_iff_saturate :
    (∀ k, K k → ∀ Q, Triple P (f ;; k) Q → Triple M k Q) ↔
    ∀ Y, Sat (observe Y) M →
      saturate K (fun Z => ∃ X, Sat (observe X) P ∧ extend f X = Z) Y := by
  constructor
  · intro h Y m k u Q t
    apply h k u Q _ Y m
    intro X p
    rw [extend_seq]
    exact t _ ⟨X,p,rfl⟩
  · intro h k u Q t Y m
    apply h Y m k u Q
    rintro _ ⟨X,p,rfl⟩
    rw [← extend_seq]; exact t X p

/-- Public cuts for all suffix contracts reduce to one fixed assertion:
the visible reachable groups. The test is relative to the given entry. -/
theorem all_cuts_iff :
    (∀ k, K k → ∀ Q, Triple P (f ;; k) Q → HasCut P f k Q) ↔
    ∀ Y, Sat (observe Y) (Reach P f) →
      saturate K (fun Z => ∃ X, Sat (observe X) P ∧ extend f X = Z) Y := by
  rw [← middle_iff_saturate]
  constructor
  · intro h k u Q t
    obtain ⟨M,a,b⟩ := h k u Q t
    exact b.strengthen (reach_le a)
  · exact fun h k u Q t => ⟨_,t.reach,h k u Q t⟩

/-- For a valid producer the largest set preserving all suffix
contracts cannot exceed the legal placements of its actual visible
outputs. Equality is precisely completeness of public cuts. -/
theorem all_cuts_eq_iff (identity : K (CSL.ret id)) (ok : Triple P f (fun _ => True)) :
    (∀ k, K k → ∀ Q, Triple P (f ;; k) Q → HasCut P f k Q) ↔
    saturate K (fun Z => ∃ X, Sat (observe X) P ∧ extend f X = Z) =
      (fun Y => Sat (observe Y) (Reach P f)) := by
  rw [all_cuts_iff]
  constructor
  · intro sub
    have t : Triple P f (Reach P f) := triple_iff_reach.mpr ⟨ok,fun _ h => h⟩
    funext Y; apply propext
    refine ⟨?_,sub Y⟩
    intro u
    apply (saturate_read identity).mpr _ _ u
    rintro _ ⟨X,p,rfl⟩
    exact t X p
  · intro e Y m; rw [e]; exact m

end
end CSL
