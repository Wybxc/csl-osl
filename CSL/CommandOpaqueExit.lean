import CSL.CommandReachable
import CSL.CommandCopyBack
import CSL.CommandVacant

/-! A limit on one-port cleanup, even with arbitrary internal allocation,
unbounded choice and loops. Work backwards from a heap with no plain
pointers and a single occurrence of an unforgeable record at the port. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}
  {ι : Fin n → Loc} {p b : Loc} {h g : Heap Loc} {w : Value Loc}
  {d : (Fin n → Loc) → Expr Loc} {lib : (Fin n → Loc) → Cmd Loc}

private theorem only_slot (op : Operand d) (ports : ∀ i, ι i ≠ p → h.get (ι i) = none)
    (read : h.get p = some w) (stop : ∀ x, w ≠ .loc x)
    (ok : slot (d ι) h = some b) : b = p := by
  have one {q} (r : Reachable ι h q) : h.get q ≠ none → q = p := by
    induction r with
    | port i =>
      intro live
      exact Classical.byContradiction fun e => live (ports i e)
    | @load x y _ edge prev =>
      rw [prev (by simp [edge]),read] at edge
      exact (stop y (Option.some.inj edge)).elim
  cases t : d ι h with
  | none => simp [slot,t] at ok
  | some v =>
    cases v with
    | loc x =>
      have reach : Reachable ι h x := reachable_iff.mpr ⟨_,op,t⟩
      have valid : h.get x ≠ none := by intro e; simp [slot,t,e] at ok
      rw [one reach valid] at t
      simpa [slot,t,read,eq_comm] using ok
    | _ => simp [slot,t] at ok

/-- If the only live entry is p, no other initial heap can reach
this output under policies avoiding the unused entries. For a single
port p the policy restriction is vacuous. -/
theorem Source.opaque_exit (src : Source lib) (ports : ∀ i, ι i ≠ p → h.get (ι i) = none)
    (data : ¬ Literal w) (final : g.get p = some w)
    (once : ∀ x, g.get x = some w → x = p)
    (terminal : ∀ x y, g.get x ≠ some (.loc y))
    {a : Allocator Loc} (avoid : ∀ i, ι i ≠ p → ∀ x, ¬ a.offers x (ι i))
    (run : lib ι h a (some g)) : h = g := by
  have stop (x) : w ≠ .loc x := fun e => terminal p x (final.trans (congrArg some e))
  have split {test : Expr Loc} {c k : Cmd Loc}
      (yes : ∀ {h : Heap Loc}, (∀ i, ι i ≠ p → h.get (ι i) = none) → c h a (some g) → h = g)
      (no : ∀ {h : Heap Loc}, (∀ i, ι i ≠ p → h.get (ι i) = none) → k h a (some g) → h = g)
      {h : Heap Loc} (free : ∀ i, ι i ≠ p → h.get (ι i) = none) (u : Cmd.branch test c k h a (some g)) : h = g := by
    unfold Cmd.branch at u
    cases v : test h with
    | none => simp [v] at u
    | some x =>
      cases x with
      | bool flag =>
        cases flag
        · exact no free (by simpa [v] using u)
        · exact yes free (by simpa [v] using u)
      | _ => simp [v] at u
  induction src generalizing h with
  | «skip» => exact (Option.some.inj run).symm
  | diverge => contradiction
  | @store dest value op expr =>
    cases read : value ι h with
    | none => simp [Cmd.store,read] at run
    | some v =>
      cases write : slot (dest ι) h with
      | none => simp [Cmd.store,read,write] at run
      | some q =>
        have eq : g = h.put q (some v) := by simpa [Cmd.store,read,write] using run
        have qp : q = p := by
          apply Classical.byContradiction
          intro neq
          have old := final
          rw [eq,Heap.get_other _ _ (Ne.symm neq)] at old
          exact neq (only_slot op ports old stop write)
        subst q
        rw [eq,Heap.get_put] at final
        cases Option.some.inj final
        rcases expr.origin read with l|⟨j,e⟩|⟨x,_,m⟩
        · exact (data l).elim
        · exact (stop _ e).elim
        · have xp : x = p := by
            apply Classical.byContradiction
            intro ne
            exact ne (once x (by rwa [eq,Heap.get_other _ _ ne]))
          subst x
          exact (eq.trans (Heap.put_same m)).symm
  | @free dest op =>
    cases write : slot (dest ι) h with
    | none => simp [Cmd.free,write] at run
    | some q =>
      have eq : g = h.put q none := by simpa [Cmd.free,write] using run
      have ne : p ≠ q := by rintro rfl; simp [eq] at final
      rw [eq,Heap.get_other _ _ ne] at final
      exact (ne (only_slot op ports final stop write).symm).elim
  | @alloc dest value _ _ =>
    cases read : value ι h <;> cases write : slot (dest ι) h <;>
      simp [Cmd.alloc,read,write] at run
    obtain ⟨b,_,eq⟩ := run
    exact (terminal _ b (by rw [eq,Heap.get_put])).elim
  | seq prefixCode _ left right =>
    obtain ⟨x,u,v⟩ := seq_normal.mp run
    cases right (fun i ne => (prefixCode.program ι).unoffered (avoid i ne) (ports i ne) u) v
    exact left ports u
  | choice _ branches =>
    obtain ⟨j,x⟩ := run
    exact branches j ports x
  | branch _ _ _ yes no => exact split yes no ports run
  | loop _ step body =>
    obtain ⟨j,go⟩ := run
    induction j generalizing h with
    | zero => contradiction
    | succ j previous =>
      rw [approx] at go
      apply split _ _ ports go
      · intro h absent m
        obtain ⟨x,u,v⟩ := seq_normal.mp m
        cases previous (fun i ne => (step.program ι).unoffered (avoid i ne) (absent i ne) u) v
        exact body absent u
      · intro h _ m
        exact (Option.some.inj m).symm


/-- A closed record that contains a pointer is not an address-valued
operand. A spare entry at an unoccupied address does not suffice. -/
theorem record_port_iff (ι : Fin n → Loc) (i : Fin n) (r : Loc) (rp : r ≠ ι i) :
    let x := Value.loc (ι i)
    let F := hsep (pt x (.pair (.loc r) .unit)) (pt (.loc r) .unit)
    (∃ c : (Fin n → Loc) → Cmd Loc, Source c ∧
      Triple (Atom F) [cmd| *x := alloc(*x) ;; {c ι}] (Atom F)) ↔
      ∃ j, ι j = r := by
  intro x F
  let p := ι i
  let w := Value.pair (.loc r) .unit
  let g := (Heap.cell r .unit).put p (some w)
  have own : F g := cell_intro (Heap.get_other _ _ rp.symm) ⟨r,rfl,rfl⟩
  have one : Atom F (Group.one g) :=
    upper_unique (cell_unique _ _ (pt_unique _ _)) (upper_atom.mpr (by rintro _ rfl; exact own))
  have other y (ne : y ≠ p) : g.get y = (Heap.cell r .unit).get y := Heap.get_other _ _ ne
  have first : g.get p = some w := Heap.get_put ..
  have empty y (ne : y ≠ p) (diff : y ≠ r) : g.get y = none :=
    (other y ne).trans (Heap.get_other _ _ diff)
  constructor
  · rintro ⟨c,src,t⟩
    apply Classical.byContradiction
    intro missing
    obtain ⟨a,avoid⟩ := avoid_ports ι
    obtain ⟨s,out,post⟩ := t.test a g one
    obtain ⟨h,openCell,run⟩ := seq_normal.mp ((out.mem g).mpr ((post g).mpr own))
    simp only [alloc,show load (val x) g = some w from first,
      show slot (val x) g = some p from slot_val p first] at openCell
    obtain ⟨b,offer,eq⟩ := openCell
    have live : ∀ j, ι j ≠ p → h.get (ι j) = none := by
      intro j ne
      have diff : ι j ≠ b := by rintro e; exact avoid j g (e.symm ▸ offer)
      rw [Option.some.inj eq,Heap.get_other _ _ ne,Heap.get_other _ _ diff]
      exact empty _ ne (fun e => missing ⟨j,e⟩)
    have data : ¬ Literal w := by
      intro l
      unfold w at l
      cases l with
      | pair e _ => cases e
    have once (y) (m : g.get y = some w) : y = p := by
      by_cases e : y = p
      · exact e
      by_cases d : y = r
      · subst y; simp [other r rp,w] at m
      rw [empty y e d] at m; contradiction
    have terminal (y b) : g.get y ≠ some (.loc b) := by
      by_cases e : y = p
      · subst y; simp [first,w]
      by_cases d : y = r
      · subst y; rw [other r rp,Heap.get_cell]; simp
      rw [empty y e d]; simp
    have original := src.opaque_exit live data first once terminal (fun j _ => avoid j) run
    have hit := congrArg (fun k => Heap.get k p) (original.symm.trans (Option.some.inj eq))
    simp [first,w] at hit
  · rintro ⟨j,live⟩
    refine ⟨fun θ => copyVia (.loc (θ i)) (.loc (θ j)),?_,?_⟩
    · unfold copyVia; cmd_source
    simp only [live]
    apply Triple.image id
    · intro s pre y m a z
      have k : y = g := (one y).mpr ((pre y).mp m)
      subst y
      exact copyVia_roundtrip rp ((other r rp).trans (Heap.get_cell ..)) first a z
    · intro s pre
      have eq : s.image id = s := Group.ext fun y =>
        ⟨by rintro ⟨_,m,rfl⟩; exact m,fun m => ⟨_,m,rfl⟩⟩
      rwa [eq]

end
end CSL.Cmd
