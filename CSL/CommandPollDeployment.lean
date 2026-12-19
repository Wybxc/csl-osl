import CSL.CommandPollLibrary
import CSL.CommandPortContracts

/-! Verify a two-port polling library in one four-cell installation.
Use that result at other wirings, arbitrary amounts and balances, and
with a different implementation of the credit operation. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {lib : (Fin 2 → Loc) → Cmd Loc}

private theorem move_due (s : Permutation Loc) (q d : Loc) (L : Nat) (b : Bool) (h : Heap Loc) :
    due (.loc q) (.loc d) L b h ↔ due (.loc (s.loc q)) (.loc (s.loc d)) L b (s.heap h) := by
  have step (i : Nat) (x : Bool) :=
    s.hsep_iff (s.pt_iff (.loc q) (.bool x)) (s.pt_iff (.loc d) (.int i)) h
  constructor
  · rintro ⟨i,x,t,u⟩
    exact ⟨i,x,t,(step i x).mp u⟩
  · rintro ⟨i,x,t,u⟩
    exact ⟨i,x,t,(step i x).mpr u⟩

/-- The first two premises about execution are full triples on one
installation, including every allocator. No standalone correctness
assumption on the poller's behavior is required. -/
theorem deploy (src : Source lib) (ι : Fin 2 → Loc) (a r : Loc)
    (distinct : [a,r,ι 0,ι 1].Nodup) (L : Nat) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    let invoice := Value.loc a
    let ledger := Value.loc r
    let P := Upper (Atom (ready q d invoice ledger 1 0))
    Triple P (lib ι) (Upper (Atom (hsep (hsep (pt invoice (.int 1)) (pt ledger (.int 0)))
      (replies q d (fun _ _ => True))))) →
    Triple P (collect q d invoice L (lib ι) [cmd| *ledger := *ledger + *invoice ;; free(invoice)])
      (Plus (Atom (pt ledger (.int 1))) (Atom (pt ledger (.int 0)))) →
    ∀ (κ : Fin 2 → Loc) (a' r' : Loc), [a',r',κ 0,κ 1].Nodup →
      ∀ (v k : Int) (pay : Cmd Loc), Program pay →
      Triple (Upper (Atom (hsep (pt (.loc a') (.int v)) (pt (.loc r') (.int k))))) pay
        (Upper (Atom (pt (.loc r') (.int (k+v))))) →
      Triple (Upper (Atom (ready (.loc (κ 0)) (.loc (κ 1)) (.loc a') (.loc r') v k)))
        (collect (.loc (κ 0)) (.loc (κ 1)) (.loc a') L (lib κ) pay)
        (Plus (Atom (pt (.loc r') (.int (k+v)))) (Atom (pt (.loc r') (.int k)))) := by
  intro q d invoice ledger P format results κ a' r' separate v k pay program credit
  have own := (library_iff src ι a r distinct L 1 0 (by decide)
    (.seq (.store (.val _) (.arith _ (.load (.val _)) (.load (.val _)))) (.free (.val _)))
    (Invoices.credit_direct invoice ledger 1 0) format).mp results
  apply payment _ _ _ _ _ v k program credit (src.program κ)
  have two (a r : Loc) (w : Fin 2 → Loc) (t : [a,r,w 0,w 1].Nodup) : w 0 ≠ w 1 :=
    List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp t).2).2 |>.1
      |> fun u e => u (by simp [e])
  obtain ⟨s,rfl⟩ := (Permutation.ports_iff ι κ).mpr (fun i j =>
    (distinct_ports (two a r ι distinct) i j).trans
      (distinct_ports (two a' r' κ separate) i j).symm)
  refine (src.triple_iff s ι ?_ ?_).mp own
  · exact s.atom_iff (s.hsep_iff (s.pt_iff _ _) (s.pt_iff _ _))
  · exact s.plus (s.upper_iff (move_due s _ _ L true)) (s.upper_iff (move_due s _ _ L false))

end
end CSL.Cmd.Poll
