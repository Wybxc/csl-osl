import CSL.CommandLogRequirement
import CSL.CommandReuse

/-! A reserved descriptor can invalidate a standalone test even if
the library never loads through it. A dangling name is enough. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc}

theorem dangling_log_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      reuseTest x ;; logTo x (.loc (ι 1)) (load (val (.loc (ι 2))))) :=
  routed_log_source reuse_source (fun _ => 0)

/-- The sole library port q initially contains d. Calling the library
in isolation can approve without a ledger, but every installation
forces rejection by blocking reuse of d. -/
theorem dangling_log (qd : q ≠ d) (qr : q ≠ r) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let P := Upper (Atom (pt x z))
    (∃ s, Resource (statusSlot d) P s) ∧
    Triple (Resource (statusSlot d) P) (reuseTest x ;; logTo x y (load (val z))) (logsBySlot x d) ∧
      ¬ Triple P (reuseTest x) (Upper (Atom (releasable x y))) := by
  intro x y z P
  have initial : ∃ s, Resource (statusSlot d) P s := by
    let h := Heap.cell q (.loc d)
    obtain ⟨f,cut,own⟩ := status_room (h := h) (d := d) (Heap.get_other _ _ qd.symm)
    have p : P (Group.one h) := upper_atom.mpr (by rintro _ rfl; simp [x,z,h])
    refine ⟨Group.one (h.join f),_,p,?_,?_⟩
    · rintro _ rfl
      exact ⟨h,f,cut,rfl,rfl,own⟩
    · rintro _ rfl
      exact ⟨_,cut,own,rfl⟩
  refine ⟨initial,?_⟩
  have baseline : Triple P [cmd| *x := #false] (Upper (Atom (releasable x y))) := by
    have put := assign_upper x z (.bool false) emp (d := val x) (e := val (.bool false))
      (fun _ _ => ⟨rfl,rfl⟩)
    rw [hsep_emp,hsep_emp] at put
    exact put.weaken (fun _ m => upper_atom.mpr fun _ i => .inl (upper_atom.mp m i))
  constructor
  · apply (routed_log d (.store (.val _) (.val _)) baseline).congr
    intro s m h i
    unfold P at m
    rw [resource_upper_atom] at m
    have row := upper_atom.mp m i
    have ptr : h.get q = some (.loc d) := load_cell row
    obtain ⟨l,f,cut,rfl,_,t,caller⟩ := row
    have held : (l.join f).get d = some (.loc t) := by
      rw [Heap.join_comm cut]
      exact Heap.join_owned (show f.get d = some (.loc t) from load_cell caller)
    have eq : [cmd| *x := #false] (l.join f) = reuseTest x (l.join f) := by
      funext a u
      apply propext
      change store (val (.loc q)) (val (.bool false)) _ a u ↔ _
      rw [reuse_eval ptr]
      simp only [store,slot_val q ptr,val,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      have diff b (o : a.offers (l.join f) b) : b ≠ d :=
        fun e => by subst b; simpa [held] using a.clear o
      constructor
      · intro e
        obtain ⟨b,o⟩ := a.ready (l.join f)
        exact ⟨b,o,by simpa [diff b o] using e⟩
      · rintro ⟨b,o,e⟩
        simpa [diff b o] using e
    exact congrArg (extend (logTo x y (load (val z)))) eq
  · intro good
    let h := Heap.cell q (.loc d)
    have p : P (Group.one h) := upper_atom.mpr (by rintro _ rfl; simp [x,z,h])
    obtain ⟨s,obs,m⟩ := good.test .allFree h p
    have hit : reuseTest x h .allFree (some (Heap.cell q (.bool true))) :=
      (reuse_eval (Heap.get_cell ..) ..).mpr
        ⟨d,Heap.get_other _ _ qd.symm,by simp [Heap.cell]⟩
    rcases upper_atom.mp m ((obs.mem _).mp hit) with no|⟨w,yes⟩
    · have fail : (Heap.cell q (.bool true)).get q = some (.bool false) := load_one no
      simp at fail
    · rw [hsep_comm] at yes
      have impossible : (Heap.cell q (.bool true)).get r = some w := load_cell yes
      simp [Heap.cell,Heap.get_other _ _ qr.symm] at impossible

end
end CSL.Cmd.Settlement
