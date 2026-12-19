import CSL.CommandTemporary
import CSL.CommandPollReplacement

/-! Reuse the two caller slots across many invoices. The original
service consumes its two working cells. The caller lends fresh copies
and restores its descriptors in reverse order. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {lib : (Fin 4 → Loc) → Cmd Loc}

/-- One uniform adapter works regardless of the invoice amounts,
balance, allocation policy or particular polling implementation. -/
theorem reusable (src : Source lib)
    (service : ∀ (ι : Fin 4 → Loc) (v k : Int),
      let r := Value.loc (ι 3)
      Triple (Upper (Atom (ready (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) r v k))) (lib ι)
        (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k))))) :
    ∃ run, Source run ∧ ∀ (ι : Fin 4 → Loc) (v k : Int),
      let T := record (.loc (ι 0)) (.loc (ι 1)) 0 .unit
      let r := Value.loc (ι 3)
      Triple (Upper (Atom (hsep T (hsep (pt (.loc (ι 2)) (.int v)) (pt r (.int k)))))) (run ι)
        (Plus (Atom (hsep T (pt r (.int (k+v))))) (Atom (hsep T (pt r (.int k))))) := by
  obtain ⟨inner,first,tick⟩ := src.temporary 1 (.int 0)
  obtain ⟨run,second,answer⟩ := first.temporary 0 .unit
  refine ⟨run,second,?_⟩
  intro ι v k T r
  let D := hsep (pt (.loc (ι 2)) (.int v)) (pt r (.int k))
  let slot := pt (.loc (ι 1)) (.int 0)
  let G := pt r (.int (k+v))
  let K := pt r (.int k)
  simp only [T,record,hsep_assoc]
  refine (answer ι .unit (hsep slot D) (Plus (Atom (hsep slot G)) (Atom (hsep slot K)))
    ?_).weaken (fun _ m => resource_plus_exact (pt_unique _ _)
      (resource_mono fusion_plus_atom m))
  intro q
  let κ := fun j : Fin 4 => if j = 0 then q else ι j
  rw [hsep_swap]
  refine (tick κ (.int 0) (hsep (pt (.loc q) .unit) D) (Plus (Atom G) (Atom K))
    ?_).weaken (fun _ m => resource_plus_exact (pt_unique _ _)
      (resource_mono fusion_plus_atom m))
  intro d
  let θ := fun j : Fin 4 => if j = 1 then d else κ j
  have t : Triple (Upper (Atom (hsep D (record (.loc q) (.loc d) 0 .unit)))) (lib θ)
      (Plus (Atom G) (Atom K)) := service θ v k
  rw [hsep_comm,record,hsep_assoc,hsep_swap] at t
  exact t

/-- The two dynamically allocated addresses are always distinct on
a live call. A formal wiring alias has no admissible initial record. -/
theorem limited_call {start T L : Nat} (lt : start < L) (le : L ≤ T)
    (ι : Fin 4 → Loc) (v k : Int) :
    let r := Value.loc (ι 3)
    Triple (Upper (Atom (ready (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) r v k))) (limited start T L ι)
      (Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))) := by
  intro r
  by_cases ne : ι 0 ≠ ι 1
  · exact limited_spec ι ne lt le v k
  · rintro X ⟨s,_,m⟩
    obtain ⟨g,t⟩ := s.live
    obtain ⟨_,_,_,_,_,_,_,sep,_,⟨x,a,rfl⟩,⟨y,b,rfl⟩⟩ := upper_atom.mp m t
    have eq : x = y := Value.loc.inj (a.symm.trans
      ((congrArg Value.loc (Classical.not_not.mp ne)).trans b))
    subst y
    simpa using sep x

end
end CSL.Cmd.Poll
