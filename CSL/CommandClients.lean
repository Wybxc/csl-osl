import CSL.CommandArithmetic
import CSL.CommandRequery
import CSL.CommandLoops
import CSL.CommandMatch

/-! The same code can be instantiated at any declared entry points.
Fixed public arguments are distinguished from dynamic pointers obtained
by a load or allocation. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}

theorem copy_source :
    Source (fun ι : Fin 3 → Loc =>
      let p := Value.loc (ι 0)
      let q := Value.loc (ι 1)
      let r := Value.loc (ι 2)
      [cmd| choose(*p := 0, *p := 1) ;; *q := *p ;; *r := (*p == *q)]) :=
  .seq (.either (.store (.port 0) (.lit (.int 0))) (.store (.port 0) (.lit (.int 1))))
    (.seq (.store (.port 1) (.load (.port 0)))
      (.store (.port 2) (.equal (.load (.port 0)) (.load (.port 1)))))

theorem four_source :
    Source (fun ι : Fin 3 → Loc =>
      let p := Value.loc (ι 0)
      let q := Value.loc (ι 1)
      let r := Value.loc (ι 2)
      [cmd| choose(*p := 0, *p := 1) ;; choose(*q := 0, *q := 1) ;; *r := (*p == *q)]) :=
  .seq (.either (.store (.port 0) (.lit (.int 0))) (.store (.port 0) (.lit (.int 1))))
    (.seq (.either (.store (.port 1) (.lit (.int 0))) (.store (.port 1) (.lit (.int 1))))
      (.store (.port 2) (.equal (.load (.port 0)) (.load (.port 1)))))

theorem save_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| *p := alloc(*p)]) :=
  .alloc (.port 0) (.load (.port 0))

theorem probe_source (i : Fin n) : Source (fun ι : Fin n → Loc => probe (.loc (ι i))) :=
  .seq (.alloc (.port i) (.lit .unit)) (.free (.load (.port i)))

theorem clear_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| {probe p} ;; *p := #()]) :=
  .seq (probe_source 0) (.store (.port 0) (.lit .unit))

/-- The retry library and the client share the same ports. No command
is given an address literal expressing the reference address. -/
theorem recheck_source {c : (Fin n → Loc) → Cmd Loc} (i j : Fin n) (u : Source c) :
    Source (fun ι => recheck (.loc (ι i)) (.loc (ι j)) (c ι)) :=
  .branch (.equal (.load (.port i)) (.port j))
    (.seq (.store (.port i) (.lit .unit))
      (.seq u (.store (.port i) (.equal (.load (.port i)) (.port j)))))
    (.store (.port i) (.lit (.bool true)))

theorem retry_source :
    Source (fun ι : Fin 2 → Loc =>
      let p := Value.loc (ι 0)
      let b := Value.loc (ι 1)
      probe p ;; recheck p b (probe p)) :=
  .seq (probe_source 0) (recheck_source 0 1 (probe_source 0))

/-- The family of possible delays may be unbounded. Each branch uses
the same slot, and the natural number is independent of allocation. -/
theorem delays_source :
    Source (fun ι : Fin 1 → Loc => choice (fun i : Nat =>
      store (val (.loc (ι 0))) (val (.int i)))) :=
  .choice (cs := fun i : Nat => fun ι => store (val (.loc (ι 0))) (val (.int i)))
    (fun i => .store (.port 0) (.lit (.int i)))

theorem delays (p : Value Loc) :
    Triple (Upper (Atom (fun h => ∃ v, pt p v h)))
      (choice (fun i : Nat => store (val p) (val (.int i))))
      (Atom (fun h => ∃ i : Nat, pt p (.int i) h)) := by
  apply (Triple.choice (fun i : Nat => overwrite p (.int i))).weaken
  rintro _ ⟨s,rfl,t⟩ h
  exact exists_congr (fun i => t i h)

theorem countdown_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| while: 0 < *p do *p := (*p - 1)]) :=
  .loop (.less (.lit (.int 0)) (.load (.port 0)))
    (.store (.port 0) (.arith _ (.load (.port 0)) (.lit (.int 1))))

theorem unbounded_countdown (p : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Upper (Atom (fun h => ∃ v, pt p v h))) R)
      ((choice (fun i : Nat => store (val p) (val (.int i)))) ;;
        [cmd| while: 0 < *p do *p := (*p - 1)])
      (Sep (Atom (pt p (.int 0))) R) := by
  have localRun := (delays p).bind ((countdown_any p).strengthen
    (fun s t => ⟨s,Group.incl_refl s,t⟩))
  exact independent localRun
    (.seq (.choice (fun _ => .store (.val _) (.val _))) (countdown_program p))
    (tight_atom _) R

theorem unbounded_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      (choice (fun i : Nat => store (val p) (val (.int i)))) ;;
        [cmd| while: 0 < *p do *p := (*p - 1)]) :=
  .seq delays_source countdown_source

theorem wait_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| while: *p do skip]) :=
  .loop (.load (.port 0)) .skip

theorem freed_guard_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      [cmd| while: *p do free(p)]) :=
  .loop (.load (.port 0)) (.free (.port 0))

theorem marking_source :
    Source (fun ι : Fin 2 → Loc =>
      let p := Value.loc (ι 0)
      let q := Value.loc (ι 1)
      [cmd| if: *p then *q := 1 else *q := 0]) :=
  .branch (.load (.port 0)) (.store (.port 1) (.lit (.int 1)))
    (.store (.port 1) (.lit (.int 0)))

theorem matching_source :
    Source (fun ι : Fin 3 → Loc =>
      let p := Value.loc (ι 0)
      let q := Value.loc (ι 1)
      let r := Value.loc (ι 2)
      [cmd| choose(*p := 0, *p := 1) ;; *r := (*p == *q)]) :=
  .seq (.either (.store (.port 0) (.lit (.int 0))) (.store (.port 0) (.lit (.int 1))))
    (.store (.port 2) (.equal (.load (.port 0)) (.load (.port 1))))

end
end CSL.Cmd
