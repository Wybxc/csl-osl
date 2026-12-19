import CSL.CommandPollObservation

/-! Change the deadline used by the caller, keeping the library
fixed. The earliest deadline witnesses success. The latest witnesses
refusal and the safety of every reply the caller might consult. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : HCtx Loc} {c pay : Cmd Loc}
  {q d : Value Loc} {lo L hi : Nat} {h : Heap Loc}

private theorem earlier (lt : L ≤ hi) {b : Bool} (m : selected q d hi b h) :
    selected q d L b h ∨ selected q d L false h := by
  obtain ⟨i,x,cells,t⟩ := (selected_cells _ _ _ _ _).mp m
  by_cases e : i < (L : Int)
  · have u : i < (hi : Int) := by omega
    exact .inl ((selected_cells _ _ _ _ _).mpr ⟨i,x,cells,by simpa [u,e] using t⟩)
  · exact .inr ((selected_cells _ _ _ _ _).mpr ⟨i,x,cells,by simp [e]⟩)

private theorem later (lt : lo ≤ L) (m : selected q d lo true h) : selected q d L true h := by
  obtain ⟨i,x,cells,t⟩ := (selected_cells _ _ _ _ _).mp m
  have before : i < (lo : Int) := by
    apply Classical.byContradiction
    intro n
    simp [n] at t
  have e : i < (L : Int) := by omega
  exact (selected_cells _ _ _ _ _).mpr ⟨i,x,cells,by simpa [before,e] using t⟩

/-- At the early endpoint only one successful decision is needed.
At the late endpoint one refusal and coverage of all replies suffice. -/
theorem between (left : lo ≤ L) (right : L ≤ hi)
    (yes : Triple P c (Lower (Upper (Atom (selected q d lo true)))))
    (safe : Triple P c (Upper (Atom (fun h => ∃ b, selected q d hi b h))))
    (no : Triple P c (Lower (Upper (Atom (selected q d hi false))))) :
    Triple P c (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) := by
  apply ((yes.both no).both safe).weaken
  rintro s ⟨⟨u,v⟩,w⟩
  obtain ⟨x,k,y⟩ := lower_upper_atom.mp u
  obtain ⟨g,j,n⟩ := lower_upper_atom.mp v
  apply plus_upper_iff.mpr
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨x,k,later left y⟩,
    lower_upper_atom.mpr ⟨g,j,(earlier right n).elim id id⟩⟩
  intro h m
  obtain ⟨b,t⟩ := upper_atom.mp w m
  cases b
  · exact .inr ((earlier right t).elim id id)
  · exact earlier right t

/-- A whole interval of client proofs reduces to its endpoints.
The source and credit implementation are the same at every deadline. -/
theorem interval_iff {lib : (Fin 2 → Loc) → Cmd Loc} (src : Source lib)
    (ι : Fin 2 → Loc) (a r : Loc) (distinct : [a,r,ι 0,ι 1].Nodup)
    (ordered : lo ≤ hi) (v k : Int) (nz : v ≠ 0) (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))))) pay
      (Upper (Atom (pt (.loc r) (.int (k+v)))))) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    let works := fun L => Triple (Upper (Atom (ready q d (.loc a) (.loc r) v k)))
      (collect q d (.loc a) L (lib ι) pay)
      (Plus (Atom (pt (.loc r) (.int (k+v)))) (Atom (pt (.loc r) (.int k))))
    (∀ L, lo ≤ L → L ≤ hi → works L) ↔ works lo ∧ works hi := by
  intro q d works
  refine ⟨fun all => ⟨all lo (Nat.le_refl _) ordered,all hi ordered (Nat.le_refl _)⟩,?_⟩
  rintro ⟨u,w⟩ L left right
  have cut := fun i => selected_iff src ι a r distinct i v k nz prog spec
  have late := (cut hi).mp w
  apply (cut L).mpr
  apply between left right (((cut lo).mp u).weaken fun _ m => (plus_upper_iff.mp m).2.1)
  · apply late.weaken
    intro s m
    apply upper_atom.mpr
    intro h j
    exact (upper_atom.mp (plus_upper_iff.mp m).1 j).elim
      (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
  · exact late.weaken fun _ m => (plus_upper_iff.mp m).2.2

end
end CSL.Cmd.Poll
