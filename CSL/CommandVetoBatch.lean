import CSL.CommandVetoLink

/-! An exact batch containing *every* ledger does not test an
upper input. A deterministic choice by payload can pass the pooled
observation without offering any individual request both decisions. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc}

def byLedger (x y : Value Loc) : Cmd Loc :=
  [cmd| if: *x then (if: *y == #() then skip else (free(y) ;; *x := #false)) else skip]

theorem byLedger_source :
    Source (fun ι : Fin 2 → Loc => byLedger (.loc (ι 0)) (.loc (ι 1))) := by
  unfold byLedger
  cmd_source

/-- Split the actual group by the existing ledger. Each nonempty
piece makes progress and contributes just one decision class. -/
theorem byLedger_batch (qr : q ≠ r) :
    let x := Value.loc q
    let y := Value.loc r
    let F := fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h
    let no := Upper (Atom (pt x (.bool false)))
    Triple (Atom F) (byLedger x y) (Plus (Upper (Atom F)) no) ∧
      Triple no (byLedger x y) no ∧
      ¬ Triple (Upper (Atom F)) (byLedger x y) (Plus (Upper (Atom F)) no) := by
  intro x y F no
  let L := fun w => hsep (pt x (.bool true)) (pt y w)
  let R := fun h => ∃ w, w ≠ .unit ∧ L w h
  let row := fun w => (Heap.cell q (.bool true)).join (Heap.cell r w)
  have own (w) : L w (row w) :=
    ⟨_,_,cell_disjoint qr _ _,rfl,by simp [x],by simp [y]⟩
  have keep : Triple (Upper (Atom (L .unit))) (byLedger x y) (Upper (Atom F)) := by
    apply branch_yes
    · exact fun _ m => upper_atom.mpr fun _ i => load_cell (upper_atom.mp m i)
    apply branch_yes
    · intro u m
      apply upper_atom.mpr
      intro g i
      have ptr := upper_atom.mp m i
      unfold L at ptr
      rw [hsep_comm] at ptr
      simp [equal,load_cell ptr,val]
    exact (skip_spec _).weaken fun _ m =>
      upper_atom.mpr fun _ i => ⟨.unit,upper_atom.mp m i⟩
  have drop : Triple (Upper (Atom R)) (byLedger x y) no := by
    apply branch_yes
    · intro u m
      apply upper_atom.mpr
      intro g i
      obtain ⟨_,_,a⟩ := upper_atom.mp m i
      exact load_cell a
    apply branch_no
    · intro u m
      apply upper_atom.mpr
      intro g i
      obtain ⟨_,off,a⟩ := upper_atom.mp m i
      unfold L at a
      rw [hsep_comm] at a
      simp [equal,load_cell a,val,off]
    have set := assign_upper x (.bool true) (.bool false) emp
      (d := val x) (e := val _) (fun _ _ => ⟨rfl,rfl⟩)
    rw [hsep_emp,hsep_emp] at set
    apply Triple.bind _ set
    have del : Triple (Upper (Atom F)) [cmd| free(y)] (Upper (Atom (pt x (.bool true)))) := by
      apply upper_exists
      intro w
      rw [hsep_comm]
      exact dispose_upper _ _ _
    apply del.strengthen
    intro u m
    apply upper_atom.mpr
    intro g i
    obtain ⟨w,_,a⟩ := upper_atom.mp m i
    exact ⟨w,a⟩
  refine ⟨(keep.plus drop).strengthen ?_,branch_no ?_ (skip_spec _),?_⟩
  · intro u m
    apply plus_upper_iff.mpr
    refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨_,(m _).mpr ⟨_,own .unit⟩,own .unit⟩,
      lower_upper_atom.mpr ⟨_,(m _).mpr ⟨_,own (.int 0)⟩,_,by simp,own (.int 0)⟩⟩
    intro g i
    obtain ⟨w,a⟩ := (m g).mp i
    by_cases e : w = .unit
    · subst w; exact .inl a
    · exact .inr ⟨w,e,a⟩
  · exact fun _ m => upper_atom.mpr fun _ i => load_one (upper_atom.mp m i)
  · intro all
    have test : Upper (Atom (L .unit)) (Group.one (row .unit)) :=
      upper_atom.mpr (by rintro _ rfl; exact own .unit)
    have full : Upper (Atom F) (Group.one (row .unit)) :=
      upper_atom.mpr (by rintro _ rfl; exact ⟨_,own .unit⟩)
    obtain ⟨u,o,b⟩ := all.test .allFree _ full
    obtain ⟨v,t,p⟩ := keep.test .allFree _ test
    obtain ⟨g,i,m⟩ := lower_upper_atom.mp (plus_upper_iff.mp b).2.2
    obtain ⟨_,a⟩ := upper_atom.mp p ((t.mem _).mp ((o.mem _).mpr i))
    have yes : g.get q = some (.bool true) := load_cell a
    have negative : g.get q = some (.bool false) := load_one m
    cases Option.some.inj (yes.symm.trans negative)


/-- Even with a private test root, checking the single exact batch
and the denial case is strictly weaker than the two upper tests. -/
theorem pooled_audit (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let F := fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h
    let no := Upper (Atom (pt x (.bool false)))
    let I := fun P => Resource (pt z old) P
    let O := fun b => Resource (pt z (.bool b)) (Upper (Atom (fun h => ∃ p v, pt p v h)))
    let run := auditedLog x y z (byLedger x y)
    (∃ u, I (Atom F) u) ∧
    Triple (I (Atom F)) run (Plus (O true) (O false)) ∧
    Triple (I no) run (O false) ∧
    ¬ Triple (I (Upper (Atom F))) run (Plus (O true) (O false)) := by
  intro x y z F no I O run
  let ρ := fun j : Fin 2 => if j = 0 then q else r
  have apart : ∀ i, ρ i ≠ d := by intro i; unfold ρ; split <;> assumption
  have made : Program (byLedger x y) := byLedger_source.program ρ
  obtain ⟨batch,reject,bad⟩ := byLedger_batch qr
  refine ⟨?_,?_,?_,fun test => bad (approve_from_audit qr qd rd byLedger_source ρ apart
    (recorded_one x) (fun _ => id) old test)⟩
  · let s : Group (Heap Loc) := ⟨F,_,.unit,_,_,cell_disjoint qr (.bool true) .unit,rfl,
      by simp [x],by simp [y]⟩
    let f := Heap.cell d old
    have free (h) (m : s.has h) : h.disj f := by
      obtain ⟨w,a,b,_,rfl,l,k⟩ := m
      rw [pt_loc] at l k
      rw [l,k]
      exact ((Heap.disj_join ..).mpr ⟨cell_disjoint qd.symm _ _,cell_disjoint rd.symm _ _⟩).symm
    refine ⟨s.image (fun h => h.join f),s,fun _ => Iff.rfl,?_,?_⟩
    · rintro _ ⟨h,m,rfl⟩
      exact ⟨h,f,free h m,rfl,m,by simp [f,z]⟩
    · exact fun h m => ⟨f,free h m,by simp [f,z],h,m,rfl⟩
  · apply (audited_outcomes d old made batch).weaken
    have size : retryOutcomes x ⊢ᶜ Upper (Atom (fun h => ∃ p v, pt p v h)) :=
      fun _ m => recorded_one x (retryOutcomes_iff.mp m).1
    intro u m
    obtain ⟨s,t,rfl,a,b⟩ := plus_iff.mp m
    exact plus_iff.mpr ⟨_,_,rfl,resource_mono size a,resource_mono size b⟩
  · apply Triple.weaken _ (resource_mono (recorded_one x))
    apply audited_fixed (r := r) d old false made
    apply reject.weaken
    exact fun _ m => upper_atom.mpr fun _ i =>
      ⟨.inl (upper_atom.mp m i),load_one (upper_atom.mp m i)⟩

end
end CSL.Cmd.Settlement
