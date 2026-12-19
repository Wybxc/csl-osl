import CSL.CommandReceiptRetry

/-! The initial contents of the publication slot can matter again
after a retry, even if every public contract through publication was
unchanged. A single policy suffices for the counterexample. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int} {c : Cmd Loc}
  {old : Value Loc}

theorem retry_receipt_hit (qt : q ≠ t) (r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit)
        (Plus (Atom (decision x y k true)) (Atom (decision x y k false))))
      ((stamp x y ;; publish x z) ;; retryReceipt x y z)
      (Lower (Upper (Atom (hsep (pt x (.bool true)) (pt z .unit))))) := by
  intro x y z
  rintro X ⟨s,obs,m⟩
  let code := (stamp x y ;; publish x z) ;; retryReceipt x y z
  let result := fun g => ∃ a h, X a (some h) ∧ code h a (some g)
  obtain ⟨h,i⟩ := s.live
  obtain ⟨a,j⟩ := origin obs i
  obtain ⟨_,d⟩ := framed_decision m i
  obtain ⟨b,o⟩ := a.ready ((Heap.cell q .unit).join (Heap.cell t .unit))
  let good := (Heap.cell q (.bool true)).join (Heap.cell t .unit)
  have live : result good := by
    refine ⟨a,h,j,(retry_receipt_eval qt d a _).mpr ⟨b,o,b,o,?_⟩⟩
    simp [good]
  refine ⟨⟨result,good,live⟩,sees_extend obs ?_ (fun _ => Iff.rfl),
    lower_upper_atom.mpr ⟨good,live,_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩⟩
  intro δ g u bad
  obtain ⟨_,d⟩ := framed_decision m (seen obs u)
  obtain ⟨_,_,_,_,e⟩ := (retry_receipt_eval qt d δ none).mp bad
  contradiction

theorem different_offers (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
    (diff : old ≠ .unit) :
    ∃ a : Allocator Loc,
      (∀ b, a.offers ((Heap.cell q .unit).join (Heap.cell t old)) b → b = r) ∧
      ¬ a.offers ((Heap.cell q .unit).join (Heap.cell t .unit)) r := by
  obtain ⟨d,avoid⟩ := InfiniteLoc.fresh [q,r,t]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at avoid
  let pick := fun h : Heap Loc => if h.get t = some .unit then d else r
  let H (w) := (Heap.cell q .unit).join (Heap.cell t w)
  have status w : (H w).get t = some w := by
    unfold H
    rw [Heap.join_comm (cell_disjoint qt _ _)]
    exact Heap.join_owned (Heap.get_cell ..)
  have former : pick (H old) = r := by simp [pick,status,diff]
  have latter : pick (H .unit) = d := by simp [pick,status]
  have a : (H old).get (pick (H old)) = none := by
    rw [former]
    exact (Heap.join_none ..).mpr ⟨Heap.get_other _ _ qr.symm,Heap.get_other _ _ rt⟩
  have b : (H .unit).get (pick (H .unit)) = none := by
    rw [latter]
    exact (Heap.join_none ..).mpr ⟨Heap.get_other _ _ avoid.1,Heap.get_other _ _ avoid.2.2⟩
  exact ⟨prefer pick,fun _ m => ((prefer_free a _).mp m).trans former,
    fun m => avoid.2.1 (((prefer_free b _).mp m).trans latter).symm⟩

/-- For every conforming reviewer, the retry contract holds exactly
when the reset restores the initial contents of the status slot. -/
theorem retry_receipt_iff (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t)
    (made : Program c)
    (check : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) (w : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z w) (reviews x y k))
        ((c ;; (stamp x y ;; publish x z)) ;; retryReceipt x y z)
        (Lower (Upper (Atom (hsep (pt x (.bool true)) (pt z .unit))))) ↔
      w = .unit := by
  intro x y z
  rw [seq_assoc c]
  constructor
  · intro success
    apply Classical.byContradiction
    intro diff
    obtain ⟨a,first,second⟩ := different_offers qr qt rt diff
    obtain ⟨s,p⟩ := review_group qr qt rt k w
    obtain ⟨_,out,m⟩ := (frame check made _).run (fixed_sees a s) p
    have ok := success _ ⟨s,fixed_sees a s,p⟩
    rw [extend_seq] at ok
    obtain ⟨_,obs,hit⟩ := ok
    obtain ⟨g,i,d⟩ := lower_upper_atom.mp hit
    obtain ⟨δ,h,j,run⟩ := (exit_iff obs g).mp i
    obtain ⟨_,stepD⟩ := framed_decision m (seen out j)
    obtain ⟨_,⟨rfl,_⟩,_⟩ := step.mp j
    obtain ⟨b,o,l,u,eq⟩ := (retry_receipt_eval qt stepD _ _).mp run
    have no : l ≠ r := by rintro rfl; exact second u
    have yes : g.get q = some (.bool true) := load_cell d
    have denial : g.get q = some (.bool false) := by
      rw [Option.some.inj eq,first b o]
      simpa [no] using (Heap.join_owned (f := Heap.cell t .unit)
        (Heap.get_cell q (.bool false)))
    cases Option.some.inj (yes.symm.trans denial)
  · rintro rfl
    exact (frame check made _).bind (retry_receipt_hit qt r k)

end
end CSL.Cmd.Settlement
