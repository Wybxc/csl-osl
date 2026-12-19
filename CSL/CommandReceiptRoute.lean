import CSL.CommandReceiptEvidence
import CSL.CommandSlices

/-! One caller, many destinations. The third operand can refer
directly to the reusable slot or fetch it through a descriptor.
There is no saved destination address during the call. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}
  {c : Cmd Loc} {P : HCtx Loc} {q r : Loc}

/-- The parameter dst is a read-only expression inserted at all
three stores. With dst = val z this is definitionally the earlier
repaired logging suffix. -/
def logTo (x y : Value Loc) (dst : Expr Loc) : Cmd Loc :=
  let clear := store dst (val .unit)
  let send := store dst [operand| **x] ;; [cmd| **x := #()]
  let again := clear ;; [cmd| free(*x) ;; {recheck x y (probe x)}]
  clear ;; ((stamp x y ;; send) ;;
    [cmd| if: *x == y then {again} else ({again} ;; *x := #())])

theorem logTo_source (i j : Fin n) {dst : (Fin n → Loc) → Expr Loc} (op : Operand dst) :
    Source (fun ι => logTo (.loc (ι i)) (.loc (ι j)) (dst ι)) := by
  have mark := (stamp_source (Loc := Loc)).reindex
    (fun m => if m = 0 then i else j)
  have again : Source (fun ι : Fin n → Loc =>
      let x := Value.loc (ι i)
      let y := Value.loc (ι j)
      store (dst ι) (val .unit) ;; [cmd| free(*x) ;; {recheck x y (probe x)}]) :=
    .seq (.store op (.lit .unit)) (.seq (.free (.load (.port i)))
      (recheck_source i j (probe_source i)))
  exact .seq (.store op (.lit .unit)) (.seq
    (.seq mark (.seq (.store op (.load (.load (.port i))))
      (.store (.load (.port i)) (.lit .unit))))
    (.branch (.equal (.load (.port i)) (.port j)) again
      (.seq again (.store (.port i) (.lit .unit)))))

/-- With the destination pointer held separately, each store in the
expanded source agrees with the corresponding direct store, even
when the surrounding client allocates, frees, and branches. -/
theorem logTo_agrees (q r d t : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    agrees (Heap.cell d (.loc t))
      (logTo x y (val (.loc t))) (logTo x y [operand| *#(Value.loc d)]) := by
  intro x y
  let z := Value.loc t
  let f := Heap.cell d (.loc t)
  let indirect := load (val (.loc d))
  have write (e : Expr Loc) : agrees f (store (val z) e) (store indirect e) := by
    intro h a sep _
    have eq : indirect (h.join f) = val z (h.join f) := by
      rw [Heap.join_comm sep]
      exact Heap.join_owned (Heap.get_cell ..)
    funext u
    simp only [store,slot,eq]
  have same (b : Cmd Loc) : agrees f b b := fun _ _ _ _ => rfl
  let ι : Fin 3 → Loc := fun i => if i = 0 then q else if i = 1 then r else t
  have retry : Program (retryReceipt x y z) := retryReceipt_source.program ι
  have clear : Program (store (val z) (val .unit)) := .store (.val _) (.val _)
  let next := [cmd| free(*x) ;; {recheck x y (probe x)}]
  have again : agrees f (retryReceipt x y z) (store indirect (val .unit) ;; next) :=
    agrees_seq clear (write _) (same _)
  apply agrees_seq clear (write _)
  apply agrees_seq (issue_source.program ι)
  · apply agrees_seq (stamp_source.program (fun i => if i = 0 then q else r)) (same _)
    exact agrees_seq (.store (.val _) (.load (.load (.val _)))) (write _) (same _)
  · exact agrees_branch (fun _ _ => rfl) (.equal (.load (.val _)) (.val _))
      again (agrees_seq retry again (same _))


/-- The two caller cells. Each request can name its own destination
and can supply any previous contents in it. -/
def statusSlot (d : Loc) : HProp Loc := fun f =>
  ∃ t, hsep (pt (.loc d) (.loc t)) (fun g => ∃ w, pt (.loc t) w g) f

/-- Audit every destination that is visible at return. A success at
a different address cannot justify this address's retry slice. -/
def logsBySlot (x : Value Loc) (d : Loc) : HCtx Loc :=
  let G := fun t (h : Heap Loc) => h.get d = some (.loc t)
  Both (Upper (Atom (fun h => ∃ t, G t h)))
    (AllOf fun t => Cond (G t)
      (Resource (pt (.loc d) (.loc t)) (retryEvidence x (.loc t))))

/-- The reviewer is used once on the whole input. Different slots
can receive different subsets of the decisions. Only the format
of returned decisions, safety and group progress are needed. -/
theorem routed_log (d : Loc) (made : Program c)
    (check : Triple P c (Upper (Atom (releasable (.loc q) (.loc r))))) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Resource (statusSlot d) P)
      (c ;; logTo x y [operand| *#(Value.loc d)])
      (logsBySlot x d) := by
  intro x y
  let D := fun t => pt (.loc d) (.loc t)
  let T := fun (t : Loc) f => ∃ w, pt (.loc t) w f
  let A := releasable x y
  let code (t : Loc) := logTo x y (val (.loc t))
  have prog (t) : Program (code t) :=
    (logTo_source (Loc := Loc) (n := 3) 0 1 (.port 2)).program
      (fun i => if i = 0 then q else if i = 1 then r else t)
  have one (t) : Triple (Upper (Atom (hsep A (T t)))) (code t) (retryEvidence x (.loc t)) := by
    rw [← resource_upper_atom]
    exact (initialize_iff t .unit).mpr (log_decisions q r t)
  apply (frame check made _).bind
  rw [resource_upper_atom]
  unfold statusSlot
  rw [hsep_exists]
  have order : (fun h => ∃ t, hsep A (hsep (D t) (T t)) h) =
      fun h => ∃ t, hsep (hsep A (T t)) (D t) h := by
    funext h
    exact propext (exists_congr fun t => by rw [hsep_comm (D t),hsep_assoc])
  rw [order]
  exact descriptor_slices d _ _ prog (logTo_agrees q r d) one

theorem routed_log_source {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc => lib (ι ∘ wire) ;;
      logTo (.loc (ι 0)) (.loc (ι 1)) (load (val (.loc (ι 2))))) :=
  .seq (src.reindex wire) (logTo_source 0 1 (.load (.port 2)))


/-- Existence of a workspace, with no choice of a uniform target
for the whole group. Real allocation is a separate operation. -/
theorem status_room {h : Heap Loc} {d : Loc} (hd : h.get d = none) :
    ∃ f, h.disj f ∧ statusSlot d f := by
  obtain ⟨t,unused⟩ := (h.put d (some .unit)).fresh
  have dt : d ≠ t := by rintro rfl; simp at unused
  rw [Heap.get_other _ _ dt.symm] at unused
  let D := Heap.cell d (.loc t)
  let T := Heap.cell t (.unit : Value Loc)
  have side : h.disj (D.join T) := by
    intro p
    by_cases x : p = d
    · exact .inl (x.symm ▸ hd)
    by_cases y : p = t
    · exact .inl (y.symm ▸ unused)
    exact .inr (by simp [D,T,Heap.cell,Heap.get_other _ _ x,Heap.get_other _ _ y])
  exact ⟨_,side,t,D,T,cell_disjoint dt _ _,rfl,by simp [D],⟨.unit,by simp [T]⟩⟩

end
end CSL.Cmd.Settlement
