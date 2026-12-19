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
