import CSL.Loop
import CSL.HeapSyntax

/-! A mailbox shared only across possible executions. There are no
concurrent updates. A disabled input may wait forever with no ledger. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {safe keep : Value Loc → HProp Loc}

/-- An exact conditional slice with separately justified nonemptiness. -/
def Selected (safe keep : Value Loc → HProp Loc) (P : Ctx Loc) : Ctx Loc :=
  Both (Upper (Atom safe)) (Both (Lower (Upper (Atom keep))) (Cond keep P))

theorem Triple.selectRows (P : Ctx Loc)
    (e : ∀ x, row safe x → ∀ a z, c x a z ↔ row keep x ∧ z = some x) :
    Triple (Selected safe keep P) c P := by
  rintro X ⟨r,h,b,m,u⟩
  have b := upper_atom.mp b
  obtain ⟨s,k,p,_⟩ := cond_hit u m
  refine ⟨s,sees_extend h ?_ ?_,p⟩
  · intro a x hx bad
    cases ((e x (b (seen h hx)) a _).mp bad).2
  · intro y; rw [k]
    constructor
    · rintro ⟨hy,g⟩
      obtain ⟨a,ha⟩ := origin h hy
      exact ⟨a,y,ha,(e y (b hy) a _).mpr ⟨g,rfl⟩⟩
    · rintro ⟨a,x,hx,t⟩
      obtain ⟨g,l⟩ := (e x (b (seen h hx)) a _).mp t
      cases Option.some.inj l
      exact ⟨seen h hx,g⟩

/-- Recover the whole slice from one execution family. A conditional
alone would say nothing about the empty slice. -/
private theorem selected_of_result {X : Collect Loc} {r s : Cap Loc} {Q : Ctx Loc}
    (e : ∀ x, row safe x → ∀ a z, c x a z ↔ row keep x ∧ z = some x)
    (h : Sees X r) (dom : Upper (Atom safe) r) (g : Sees (extend c X) s) (post : Q s) :
    Selected safe keep Q r := by
  have slice (y) : s.has y ↔ r.has y ∧ row keep y := by
    rw [exit_iff g]
    constructor
    · rintro ⟨a,x,u,t⟩
      have m := seen h u
      obtain ⟨k,d⟩ := (e _ (upper_atom.mp dom m) a _).mp t
      cases Option.some.inj d
      exact ⟨m,k⟩
    · rintro ⟨m,k⟩
      obtain ⟨a,u⟩ := origin h m
      exact ⟨a,y,u,(e _ (upper_atom.mp dom m) a _).mpr ⟨k,rfl⟩⟩
  obtain ⟨y,m⟩ := s.live
  refine ⟨dom,lower_upper_atom.mpr ⟨y,(slice y).mp m⟩,fun u eq => ?_⟩
  have same : u = s := Group.ext fun x => (eq x).trans (slice x).symm
  rw [same]; exact post

/-- Among groups of admissible rows the filtering precondition is exact. -/
theorem select_iff {P Q : Ctx Loc}
    (e : ∀ x, row safe x → ∀ a z, c x a z ↔ row keep x ∧ z = some x)
    (dom : P ⊢ᶜ Upper (Atom safe)) :
    Triple P c Q ↔ (P ⊢ᶜ Selected safe keep Q) := by
  constructor
  · intro t r m
    obtain ⟨s,g,u⟩ := t.run (spread_sees r) m
    exact selected_of_result e (spread_sees r) (dom m) g u
  · exact fun u => (Triple.selectRows Q e).strengthen u

/-- Bind has a converse here, even when the first computation can
correlate its outputs with the policy. Both premises on the right are
ordinary triples. No bound on rows outside the filter domain is assumed. -/
theorem bind_select_iff {f : Comp Loc} {P Q : Ctx Loc}
    (e : ∀ x, row safe x → ∀ a z, c x a z ↔ row keep x ∧ z = some x) :
    Triple P f (Selected safe keep Q) ↔
      Triple P f (Upper (Atom safe)) ∧ Triple P (f ;; c) Q := by
  constructor
  · exact fun t => ⟨t.weaken (fun _ m => m.1),t.bind (Triple.selectRows Q e)⟩
  · rintro ⟨t,u⟩ X m
    obtain ⟨r,h,dom⟩ := t X m
    obtain ⟨s,g,q⟩ := u X m
    rw [extend_seq] at g
    exact ⟨r,h,selected_of_result e h dom g q⟩

namespace Gate
def flagged (p : Loc) (b : Bool) : HProp Loc := fun h => h.get p = some (.bool b)
def installed (p : Loc) : HProp Loc := fun h => ∃ b, flagged p b h

/-- The public interface speaks only about input and output assertions. -/
structure Filter (p : Loc) (f : Comp Loc) : Prop where
  program : Prog f
  select : ∀ P, Triple (Selected (fun _ => installed p) (fun _ => flagged p true) P) f P

end Gate
end
end CSL
