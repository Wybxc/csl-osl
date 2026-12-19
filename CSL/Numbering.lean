import CSL.Contracts
import CSL.Receipt

/-! A ledger client that does not know which numbering policy the
submission library uses. A request group may contain many old ledger
contents. A batch may contain many request numbers. -/
namespace CSL.Numbering
noncomputable section
open Receipt
variable {j : Addr} {c k : Comp Word}

/-- One request number with any nonempty set of old ledger values. -/
def pending (j : Addr) : Ctx Word :=
  Alt fun n => Fusion (Alt fun w => AtRow (before j w n))

/-- Every published receipt is recorded. Both decisions occur. -/
def posted (j : Addr) : Ctx Word :=
  Both (Upper (Atom fun v => pt j.val v))
    (AllOf fun b => Lower (Upper (Atom fun v _ => v.accepted = b)))

/-- No commitment to the number, the heap, or the set of decisions. -/
def sameNumber : Ctx Word :=
  Alt fun n => Upper (Atom fun v _ => v.number = n)

theorem joint (j : Addr) : Tight (Both (posted j) sameNumber) := by
  intro s t h g d
  apply Group.eq_of_incl d
  obtain ⟨n,same⟩ := g.2
  rintro ⟨⟨a,m⟩,f⟩ hx
  obtain ⟨⟨⟨b,l⟩,u⟩,hy,e⟩ := lower_upper_atom.mp (h.1.2 a)
  change b = a at e; subst b
  have en : m = n := upper_atom.mp same hx
  have el : l = n := upper_atom.mp same (d hy)
  have ef : f = Heap.cell j (entry m a) := by
    simpa only [row,pt_loc,entry] using upper_atom.mp g.1.1 hx
  have eu : u = Heap.cell j (entry l a) := by
    simpa only [row,pt_loc,entry] using upper_atom.mp h.1.1 hy
  subst f; subst u; subst m; subst l; exact hy

theorem posted_fusion (j : Addr) : Fusion (posted j) = posted j := by
  funext r; apply propext; constructor
  · rintro ⟨J,inst,s,rfl,g⟩
    refine ⟨upper_atom.mpr ?_,?_⟩
    · rintro _ ⟨i,h⟩; exact upper_atom.mp (g i).1 h
    · intro b; obtain ⟨i⟩ := inst
      obtain ⟨y,hy,e⟩ := lower_upper_atom.mp ((g i).2 b)
      exact lower_upper_atom.mpr ⟨y,⟨i,hy⟩,e⟩
  · exact fun h => into_fusion _ h

/-- Two independent ordinary specifications are all the caller needs. -/
theorem isolated (prog : Prog c) (t : Triple (pending j) c (posted j))
    (aux : Triple (pending j) c sameNumber) (R : HCtx Word) :
    Triple (Sep (pending j) R) c (Sep (posted j) R) :=
  t.independent_with prog aux (joint j) R

/-- The client keeps a single complete background across the entire batch.
Every number that actually occurs has both decisions in its *full* slice. -/
theorem batch (prog : Prog c) (t : Triple (pending j) c (posted j))
    (aux : Triple (pending j) c sameNumber) (R : HCtx Word) :
    Triple (Sep (Fusion (pending j)) R) c
      (Sep (Both (posted j) (AllOf fun n =>
        Cond (fun v _ => v.number = n) (posted j))) R) := by
  have cover : Fusion (Both (posted j) sameNumber) =
      AllOf (fun n => Cond (fun v _ => v.number = n) (posted j)) := by
    unfold sameNumber
    rw [fusion_by_key Word.number,posted_fusion]
  apply (Triple.independent_fusion (P := pending j) (Q := Both (posted j) sameNumber)
    (fun T => (t.both aux).independent prog (joint j) (· = T)) R).weaken
  rintro r ⟨s,T,d,e,q,g⟩
  refine ⟨s,T,d,e,⟨?_,by rw [← cover]; exact q⟩,g⟩
  rw [← posted_fusion]
  obtain ⟨J,inst,u,b,h⟩ := q
  exact ⟨J,inst,u,b,fun i => (h i).1⟩

theorem logged_post (j : Addr) (n : Nat) :
    logged j n ⊢ᶜ Both (posted j) sameNumber := by
  intro s h
  have rows (x) (hx : s.has x) : x = after j n true ∨ x = after j n false := (h x).mp hx
  refine ⟨⟨upper_atom.mpr ?_,?_⟩,n,upper_atom.mpr ?_⟩
  · intro x hx; rcases rows x hx with rfl|rfl <;> exact ⟨j,rfl,rfl⟩
  · intro b
    refine lower_upper_atom.mpr ⟨after j n b,(h _).mpr ?_,rfl⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl
  · intro x hx; rcases rows x hx with rfl|rfl <;> exact rfl

/-- A whole implementation family. The caller is given neither the map
nor a proof of its injectivity. Collisions are permitted. -/
def assign (encode : Nat → Nat) (k : Comp Word) (j : Addr) : Comp Word :=
  ret (fun v => request (encode v.number)) ;; submit k j

theorem assign_prog (ok : Service k) (encode : Nat → Nat) (j : Addr) :
    Prog (assign encode k j) := .seq (.ret _) (ok.submitProg j)

theorem assign_one (ok : Service k) (encode : Nat → Nat) (j : Addr)
    (w : Word) (n : Nat) :
    Triple (AtRow (before j w n)) (assign encode k j) (logged j (encode n)) := by
  apply Triple.bind _ (ok.client j w (encode n))
  exact Triple.point fun _ _ => Iff.rfl

theorem assign_specs (ok : Service k) (encode : Nat → Nat) (j : Addr) :
    Triple (pending j) (assign encode k j) (posted j) ∧
    Triple (pending j) (assign encode k j) sameNumber := by
  have group (n) : Triple (Fusion (Alt fun w => AtRow (before j w n)))
      (assign encode k j) (logged j (encode n)) := by
    have t := (Triple.alt (A := fun w => AtRow (before j w n))
      (fun w => assign_one ok encode j w n)).fusion
    simpa only [logged,fusion_atom] using t
  have t : Triple (pending j) (assign encode k j) (Both (posted j) sameNumber) :=
    Triple.alt (fun n => (group n).weaken (logged_post _ _))
  exact ⟨t.weaken (fun _ h => h.1),t.weaken (fun _ h => h.2)⟩

end
end CSL.Numbering
