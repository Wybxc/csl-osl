import CSL.Contracts
import CSL.Receipt

/-! A ledger client that does not know which numbering policy the
submission library uses. A request group may contain many old ledger
contents. A batch may contain many request numbers. -/
namespace CSL.Numbering
noncomputable section
open Receipt HeapLang
variable {Loc : Type} [InfiniteLoc Loc] {j : Loc} {c k : Comp Loc}

/-- One request number with any nonempty set of old ledger values. -/
def pending (j : Loc) : Ctx Loc :=
  Alt fun n => Fusion (Alt fun w => AtRow (before j w n))

/-- A key is present only on well-formed receipts. -/
def numbered (v : Value Loc) (n : Nat) := ∃ b, v = entry n b

omit [InfiniteLoc Loc] in
theorem unique_number (v : Value Loc) (m n : Nat) (h : numbered v m) (g : numbered v n) :
    m = n := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,e⟩ := g
  have eq := Value.int.inj (Value.pair.inj e).1; omega

/-- Every published receipt is recorded. Both decisions occur. -/
def posted (j : Loc) : Ctx Loc :=
  Both (Upper (Atom fun v h => (∃ n, numbered v n) ∧ pt (.loc j) v h))
    (AllOf fun b => Lower (Upper (Atom fun v _ => ∃ n, v = entry n b)))

/-- Neither a particular number nor a particular decision is promised. -/
def sameNumber : Ctx Loc :=
  Alt fun n => Upper (Atom fun v _ => numbered v n)

theorem joint (j : Loc) : Tight (Both (posted j) sameNumber) := by
  intro s t h g d
  apply Group.eq_of_incl d
  obtain ⟨n,same⟩ := g.2
  rintro ⟨v,f⟩ hx
  obtain ⟨b,e⟩ := upper_atom.mp same hx
  change v = entry n b at e; subst v
  obtain ⟨⟨w,u⟩,hy,m,e⟩ := lower_upper_atom.mp (h.1.2 b)
  change w = entry m b at e; subst w
  have en : m = n := unique_number _ _ _ ⟨b,rfl⟩ (upper_atom.mp same (d hy))
  subst m
  have ef : f = Heap.cell j (entry n b) := by
    simpa only [pt_loc] using (upper_atom.mp g.1.1 hx).2
  have eu : u = Heap.cell j (entry n b) := by
    simpa only [pt_loc] using (upper_atom.mp h.1.1 hy).2
  subst f; subst u; exact hy

theorem posted_fusion (j : Loc) : Fusion (posted j) = posted j := by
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
    (aux : Triple (pending j) c sameNumber) (R : HCtx Loc) :
    Triple (Sep (pending j) R) c (Sep (posted j) R) :=
  t.independent_with prog aux (joint j) R

/-- The client keeps a single complete background across the entire batch.
Every number that actually occurs has both decisions in its *full* slice. -/
theorem batch (prog : Prog c) (t : Triple (pending j) c (posted j))
    (aux : Triple (pending j) c sameNumber) (R : HCtx Loc) :
    Triple (Sep (Fusion (pending j)) R) c
      (Sep (Both (posted j) (AllOf fun n =>
        Cond (fun v _ => numbered v n) (posted j))) R) := by
  have cover : Fusion (Both (posted j) sameNumber) =
      Both (Upper (Atom fun v _ => ∃ n, numbered v n))
        (AllOf (fun n => Cond (fun v _ => numbered v n) (posted j))) := by
    unfold sameNumber
    rw [fusion_by_partial_key numbered unique_number,posted_fusion]
  apply (Triple.independent_fusion (P := pending j) (Q := Both (posted j) sameNumber)
    (fun T => (t.both aux).independent prog (joint j) (· = T)) R).weaken
  rintro r ⟨s,T,d,e,q,g⟩
  refine ⟨s,T,d,e,⟨?_,(show Both _ _ s from cover ▸ q).2⟩,g⟩
  rw [← posted_fusion]
  obtain ⟨J,inst,u,b,h⟩ := q
  exact ⟨J,inst,u,b,fun i => (h i).1⟩

theorem logged_post (j : Loc) (n : Nat) :
    logged j n ⊢ᶜ Both (posted j) sameNumber := by
  intro s h
  have rows (x) (hx : s.has x) : x = after j n true ∨ x = after j n false := (h x).mp hx
  refine ⟨⟨upper_atom.mpr ?_,?_⟩,n,upper_atom.mpr ?_⟩
  · intro x hx; rcases rows x hx with rfl|rfl <;> exact ⟨⟨n,_,rfl⟩,j,rfl,rfl⟩
  · intro b
    refine lower_upper_atom.mpr ⟨after j n b,(h _).mpr ?_,n,rfl⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl
  · intro x hx; rcases rows x hx with rfl|rfl <;> exact ⟨_,rfl⟩

/-- A whole implementation family. The caller is given neither the map
nor a proof of its injectivity. Collisions are permitted. -/
def renumber (encode : Nat → Nat) : Comp Loc :=
  fromInput fun x => arith (fun i _ => Int.ofNat (encode i.toNat)) (var x) (int 0)

theorem on_request (encode : Nat → Nat) (n : Nat) (h : Heap Loc) :
    renumber encode (request n,h) = pure (request (encode n),h) := by
  change (Raw.intOp (fun i _ => .int (encode i.toNat)) (Raw.val (.int n)) (Raw.val (.int 0))).run
    (request n,h) = _
  rw [Raw.intOp_int]; rfl

def assign (encode : Nat → Nat) (k : Comp Loc) (j : Loc) : Comp Loc :=
  renumber encode ;; submit k j

theorem assign_prog (ok : Service k) (encode : Nat → Nat) (j : Loc) :
    Prog (assign encode k j) := .seq (fromInput_prog _) (ok.submitProg j)

theorem assign_one (ok : Service k) (encode : Nat → Nat) (j : Loc)
    (w : Value Loc) (n : Nat) :
    Triple (AtRow (before j w n)) (assign encode k j) (logged j (encode n)) := by
  apply Triple.bind _ (ok.client j w (encode n))
  apply Triple.point; intro a z
  rw [before,on_request]; rfl

theorem assign_specs (ok : Service k) (encode : Nat → Nat) (j : Loc) :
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
