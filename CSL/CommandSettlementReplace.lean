import CSL.CommandSettlement
import CSL.CommandReplacement

/-! A payment with scratch storage can be replaced by a direct update,
even if the next command is allocator-sensitive. Approval, amount and
balance can be correlated arbitrarily. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Cmd Loc} {P Q : HCtx Loc}
  (p a q r : Value Loc) (n k : Int)

theorem settle_program (hc : Program c) : Program (settle p q r c) :=
  .seq (.seq hc (.branch (.load (.val _))
    (.store (.val _) (.arith _ (.load (.val _)) (.load (.load (.val _))))) .skip))
    (.seq (.free (.load (.val _))) (.store (.val _) (.val _)))

/-- A single decision is enough for this contract. The caller does not
have to supply an approved and a declined version of the same amount. -/
theorem per_request (b : Bool)
    (service : Triple (Atom (request p a n)) c (Upper (Atom (ticket p a n))))
    (hc : Program c) :
    Triple (Upper (Atom (hsep (request p a n) (decision q r k b)))) (settle p q r c)
      (Atom (hsep (request p a n) (decision q r (k+n) b))) := by
  have prep := frame (service.strengthen
    (upper_unique (cell_unique _ _ (pt_unique _ _)))) hc (decision q r k b)
  rw [resource_upper_atom] at prep
  have flag : Resource (decision q r k b) (Upper (Atom (ticket p a n))) ⊢ᶜ
      Upper (Atom (fun h => load (val q) h = some (.bool b))) := by
    rintro _ ⟨_,_,m,_⟩
    apply upper_atom.mpr
    intro h i
    obtain ⟨g,f,o,rfl,_,d⟩ := m h i
    rw [Heap.join_comm o]
    exact (ReadOnly.load (.val q)).frame o.symm (load_cell d)
  have finish := (close p a n _).weaken (state_unique p a q r n (k+n) b)
  cases b
  · exact (prep.bind (branch_no flag (skip_spec _))).bind finish
  · exact (prep.bind (branch_yes flag (credit p a q r n k))).bind finish

/-- The reference command uses the caller's request cell directly. -/
theorem in_place (b : Bool) :
    Triple (Upper (Atom (hsep (request p a n) (decision q r k b))))
      [cmd| if: *q then *r := *r + *a else skip]
      (Atom (hsep (request p a n) (decision q r (k+n) b))) := by
  apply Triple.weaken _ (state_unique p a q r n (k+n) b)
  have flag : Upper (Atom (hsep (request p a n) (decision q r k b))) ⊢ᶜ
      Upper (Atom (fun h => load (val q) h = some (.bool b))) := by
    intro s g
    apply upper_atom.mpr
    intro h i
    have u := upper_atom.mp g i
    rw [hsep_comm,decision,hsep_assoc] at u
    exact load_cell u
  cases b
  · exact branch_no flag (skip_spec _)
  · apply branch_yes flag
    simp only [decision,↓reduceIte]
    rw [hsep_comm (request p a n),hsep_comm (request p a n),hsep_assoc,hsep_assoc,
      hsep_swap (pt q _) (pt r _),hsep_swap (pt q _) (pt r _)]
    apply assign_upper
    intro h m
    have balance := load_cell m
    rw [← hsep_assoc,hsep_comm,request,hsep_comm (pt p _),hsep_assoc] at m
    exact ⟨rfl,by simp [arith,balance,load_cell m]⟩

theorem in_place_source {m : Nat} (i j l : Fin m) :
    Source (fun ι : Fin m → Loc =>
      let a := Value.loc (ι i)
      let q := Value.loc (ι j)
      let r := Value.loc (ι l)
      [cmd| if: *q then *r := *r + *a else skip]) := by
  cmd_source


/-- Arbitrary correlated amounts, decisions and ledger balances.
A caller may keep any additional heap, including a cell at the ledger
address in a declined request, if that cell is outside the footprint. -/
theorem replace_in_place
    (service : ∀ n, Triple (Atom (request p a n)) c (Upper (Atom (ticket p a n))))
    (hc : Program c)
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ n k b,
      hsep (hsep (request p a n) (decision q r k b)) (fun _ => True) h)))
    (suffix : Cmd Loc) :
    Triple P (settle p q r c ;; suffix) Q ↔
      Triple P ([cmd| if: *q then *r := *r + *a else skip] ;; suffix) Q := by
  apply replace_local
    (A := fun (n,k,b) => hsep (request p a n) (decision q r k b))
    (B := fun (n,k,b) => hsep (request p a n) (decision q r (k+n) b))
    (settle_program p q r hc)
    (.branch (.load (.val _)) (.store (.val _) (.arith _ (.load (.val _)) (.load (.val _)))) .skip)
  · rintro ⟨n,k,b⟩
    exact per_request p a q r n k b (service n) hc
  · rintro ⟨n,k,b⟩
    exact in_place p a q r n k b
  · simpa only [Prod.exists] using cover

/-- An arbitrary functional contract admits independent framing on
this domain. The local contracts fix answers at each request, even
when the functional postcondition allows several nested groups. -/
theorem frame_mixed
    (service : ∀ n, Triple (Atom (request p a n)) c (Upper (Atom (ticket p a n))))
    (hc : Program c)
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ n k b,
      hsep (hsep (request p a n) (decision q r k b)) (fun _ => True) h)))
    (spec : Triple P (settle p q r c) Q) (R : HCtx Loc) :
    Triple (Sep P R) (settle p q r c) (Sep Q R) := by
  apply independent_local
    (A := fun (n,k,b) => hsep (request p a n) (decision q r k b))
    (D := fun (n,k,b) => Atom (hsep (request p a n) (decision q r (k+n) b)))
    spec (settle_program p q r hc)
  · rintro ⟨n,k,b⟩
    exact per_request p a q r n k b (service n) hc
  · rintro ⟨n,k,b⟩; exact tight_atom _
  · simpa only [Prod.exists] using cover


/-- The entries of a batch can carry different amounts, decisions,
balances and arbitrary private record groups. An additional independent
caller frame is preserved for the entire batch. Each entry contributes
a nonempty set; equal outputs can coincide. -/
theorem mixed_batch {I : Type} [Nonempty I]
    (service : ∀ n, Triple (Atom (request p a n)) c (Upper (Atom (ticket p a n))))
    (hc : Program c) (amount balance : I → Int) (approved : I → Bool)
    (privateData : I → HCtx Loc) (R : HCtx Loc) :
    let records := fun (k : I → Int) => SumOf fun i =>
      Sep (Atom (hsep (request p a (amount i)) (decision q r (k i) (approved i))))
        (privateData i)
    Triple (Sep (records balance) R) (settle p q r c)
      (Sep (records (fun i => balance i + amount i)) R) := by
  intro records
  refine frame_mixed p a q r service hc ?_ ?_ R
  · rintro _ ⟨groups,rfl,entries⟩
    apply upper_atom.mpr
    rintro h ⟨i,m⟩
    obtain ⟨_,_,state,_,_,split⟩ := entries i
    obtain ⟨x,f,d,rfl,own,_⟩ := (split h).mp m
    exact ⟨_,_,_,x,f,d,rfl,(state x).mp own,trivial⟩
  · unfold records
    apply Triple.sumOf
    intro i
    have one := per_request p a q r (amount i) (balance i) (approved i)
      (service _) hc
    apply independent _ (settle_program p q r hc) (tight_atom _)
    exact one.strengthen (fun s m => ⟨s,Group.incl_refl s,m⟩)

end
end CSL.Cmd.Settlement
