import CSL.Replace

/-! Ordinary postconditions of fixed experiments. Distinguish the
implications between two executions from consequences shared by a
family. All collections below have exactly the same two visible rows. -/
namespace CSL.HeapLang.TwoRows
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] (W : TwoRows Loc)
  {D T : Nat → Prop} {c : Comp Loc}

/-- On the empty row allow failures of precisely the requests outside D.
On the owned row make successes available for exactly T. The losses for
all requests and a neutral empty run are always present. -/
def inputs (D T : Nat → Prop) : Collect Loc := fun a z =>
  (a = W.d 0 ∧ z = some W.x) ∨
  (∃ i, ¬ D i ∧ a = W.d (i+1) ∧ z = some W.x) ∨
  (∃ i, a = W.b i ∧ z = some W.y) ∨
  (∃ i, T i ∧ a = W.a i ∧ z = some W.y)

theorem visible (D T : Nat → Prop) :
    Sees (W.inputs D T) ((Group.one W.x).union (Group.one W.y)) := by
  constructor
  · rintro ⟨_,⟨_,e⟩|⟨_,_,_,e⟩|⟨_,_,e⟩|⟨_,_,_,e⟩⟩ <;> cases e
  · intro x
    constructor
    · rintro ⟨_,⟨_,e⟩|⟨_,_,_,e⟩|⟨_,_,e⟩|⟨_,_,_,e⟩⟩
      · exact .inl (Option.some.inj e)
      · exact .inl (Option.some.inj e)
      · exact .inr (Option.some.inj e)
      · exact .inr (Option.some.inj e)
    · rintro (rfl|rfl)
      · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,.inr (.inr (.inl ⟨0,rfl,rfl⟩))⟩

private theorem results (D T : Nat → Prop) (c : Comp Loc) (z) :
    observe (extend c (W.inputs D T)) z ↔
      c W.x (W.d 0) z ∨ (∃ i, ¬ D i ∧ c W.x (W.d (i+1)) z) ∨
      (∃ i, c W.y (W.b i) z) ∨ (∃ i, T i ∧ c W.y (W.a i) z) := by
  constructor
  · rintro ⟨a,t⟩
    rcases (Outcome.bind_mem ..).mp t with ⟨_,e⟩|⟨x,m,u⟩
    · exact ((W.visible D T).safe ⟨a,e⟩).elim
    rcases m with ⟨rfl,e⟩|⟨i,d,rfl,e⟩|⟨i,rfl,e⟩|⟨i,d,rfl,e⟩ <;> cases Option.some.inj e
    · exact .inl u
    · exact .inr (.inl ⟨i,d,u⟩)
    · exact .inr (.inr (.inl ⟨i,u⟩))
    · exact .inr (.inr (.inr ⟨i,d,u⟩))
  · rintro (u|⟨i,d,u⟩|⟨i,u⟩|⟨i,d,u⟩)
    · exact ⟨_,(Outcome.bind_mem ..).mpr (.inr ⟨_,.inl ⟨rfl,rfl⟩,u⟩)⟩
    · exact ⟨_,(Outcome.bind_mem ..).mpr (.inr ⟨_,.inr (.inl ⟨i,d,rfl,rfl⟩),u⟩)⟩
    · exact ⟨_,(Outcome.bind_mem ..).mpr (.inr ⟨_,.inr (.inr (.inl ⟨i,rfl,rfl⟩)),u⟩)⟩
    · exact ⟨_,(Outcome.bind_mem ..).mpr (.inr ⟨_,.inr (.inr (.inr ⟨i,d,rfl,rfl⟩)),u⟩)⟩

theorem request (D T : Nat → Prop) (i : Nat) :
    let out := observe (extend (fromInput (replaceIf (i+1))) (W.inputs D T))
    (out none ↔ ¬ D i) ∧ (out (some W.win) ↔ T i) := by
  intro out
  unfold out
  rw [W.results,W.results]
  constructor
  · constructor
    · rintro (e|⟨j,d,e⟩|⟨j,e⟩|⟨j,_,e⟩)
      · cases (W.empty i 0).1.mp e
      · exact Nat.succ.inj ((W.empty i _).1.mp e) ▸ d
      · exact ((W.miss i j).1 e).elim
      · exact ((W.hit i j).1 e).elim
    · exact fun d => .inr (.inl ⟨i,d,(W.empty i _).1.mpr rfl⟩)
  · constructor
    · rintro (e|⟨j,_,e⟩|⟨j,e⟩|⟨j,d,e⟩)
      · exact ((W.empty i 0).2 e).elim
      · exact ((W.empty i _).2 e).elim
      · exact ((W.miss i j).2 e).elim
      · rw [(W.hit i j).2.mp e]; exact d
    · exact fun d => .inr (.inr (.inr ⟨i,d,(W.hit i i).2.mpr rfl⟩))

/-- Removing just one success makes no change to an experiment that
is safe at the corresponding empty source. This uses locality. -/
theorem redundant (p : Prog c) (D : Nat → Prop) (i : Nat)
    (safe : ¬ c W.x (W.d (i+1)) none) :
    observe (extend c (W.inputs D (· ≠ i))) =
      observe (extend c (W.inputs D (fun _ => True))) := by
  funext z; apply propext
  rw [W.results,W.results]
  constructor
  · rintro (h|h|h|⟨j,_,e⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨j,trivial,e⟩))
  · rintro (h|h|h|⟨j,_,e⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    by_cases d : j = i
    · subst j
      rw [W.gate c p i safe] at e
      exact .inr (.inr (.inl ⟨i,e⟩))
    · exact .inr (.inr (.inr ⟨j,d,e⟩))

private theorem outside {Q : Ctx Loc}
    (valid : Sat (observe (extend c (W.inputs D T))) Q) :
    ∀ j, c W.x (W.d (j+1)) none → D j := by
  obtain ⟨_,h,_⟩ := valid
  exact fun j e => Classical.byContradiction fun d =>
    h.safe ((W.results ..).mpr (.inr (.inl ⟨j,d,e⟩)))


/-- The separating postcondition says that some requested reply is
absent. Every actual member lacks one. Their unbounded comparison has
all of them together. The client is valid on both sides. -/
theorem missing_reply (D : Nat → Prop) :
    ∃ (k : Var → Expr Loc) (Q : Ctx Loc),
      (∀ i, D i → Sat (observe (extend (fromInput k) (W.inputs D (· ≠ i)))) Q) ∧
      Sat (observe (extend (fromInput k) (W.inputs D (fun _ => True)))) (fun r => ¬ Q r) := by
  let I := {i // D i}
  let number : I → Nat := Subtype.val
  let tests := fun i : I => replaceIf (Loc := Loc) (number i+1)
  let k := survey number tests
  let y : I → Row Loc := fun i => (.pair (.int (number i)) W.win.1,W.win.2)
  have inj : ∀ i j, number i = number j → i = j := fun _ _ h => Subtype.ext h
  have valid (T : Nat → Prop) :
      Sat (observe (extend (fromInput k) (W.inputs D T))) (fun _ => True) := by
    apply survey_valid (S := fun Z => ∃ R, Z = W.inputs D R) _ number tests _ _ ⟨T,rfl⟩
    · rintro _ ⟨R,rfl⟩; exact ⟨_,W.visible D R⟩
    · rintro i _ ⟨R,rfl⟩ e
      exact (W.request D R (number i)).1.mp e i.property
  have reply (T : Nat → Prop) (i : I) :
      observe (extend (fromInput k) (W.inputs D T)) (some (y i)) ↔ T (number i) :=
    (survey_row inj tests _ i W.win).trans (W.request D T (number i)).2
  refine ⟨k,fun r => ∃ i, ¬ r.has (y i),?_,?_⟩
  · intro i h
    obtain ⟨s,m,_⟩ := valid (· ≠ i)
    exact ⟨s,m,⟨i,h⟩,fun e => (reply _ _).mp ((m.mem _).mpr e) rfl⟩
  · obtain ⟨s,m,_⟩ := valid (fun _ => True)
    refine ⟨s,m,?_⟩
    rintro ⟨i,h⟩
    exact h ((m.mem _).mp ((reply _ i).mpr trivial))

/-- Any experiment that separates the family from the full set of
replies must have exactly D as its failure set on the empty sources.
This holds even for the larger class used to prove locality. -/
theorem necessary_failures (p : Prog c) (ne : ∃ i, D i) {Q : Ctx Loc}
    (yes : ∀ i, D i → Sat (observe (extend c (W.inputs D (· ≠ i)))) Q)
    (no : ¬ Sat (observe (extend c (W.inputs D (fun _ => True)))) Q) :
    ∀ i, c W.x (W.d (i+1)) none ↔ D i := by
  obtain ⟨j,m⟩ := ne
  intro i
  refine ⟨W.outside (yes j m) i,fun u => Classical.byContradiction fun ok => ?_⟩
  apply no
  rw [← W.redundant p D i ok]
  exact yes i u

/-- Even allowing all postconditions on each of finitely many tests
does not determine all public observations. Both inputs are legal and
have the same fixed two rows, independently of the number of tests. -/
theorem finite_misses {m : Nat} (f : Fin m → Comp Loc) (gen : ∀ j, Prog (f j)) :
    let r := (Group.one W.x).union (Group.one W.y)
    ∃ X Y : Collect Loc, Sees X r ∧ Sees Y r ∧
      (∀ j Q, Sat (observe (extend (f j) X)) Q ↔ Sat (observe (extend (f j) Y)) Q) ∧
      ∃ (k : Var → Expr Loc) (Q : Ctx Loc), Sat (observe (extend (fromInput k) X)) Q ∧
        ¬ Sat (observe (extend (fromInput k) Y)) Q := by
  intro r
  let fails := fun j i => f j W.x (W.d (i+1)) none
  have pick (j) : ∃ i, (∃ u, fails j u) → fails j i := by
    by_cases e : ∃ u, fails j u
    · obtain ⟨i,u⟩ := e; exact ⟨i,fun _ => u⟩
    · exact ⟨0,fun h => (e h).elim⟩
  obtain ⟨idx,d⟩ := Classical.axiomOfChoice pick
  have fresh (xs : List (Fin m)) : ∃ n, ∀ j ∈ xs, idx j ≠ n := by
    have bound (ys : List (Fin m)) : ∃ n, ∀ j ∈ ys, idx j < n := by
      induction ys with
      | nil => exact ⟨0,by simp⟩
      | cons a ys ih =>
        obtain ⟨n,h⟩ := ih
        refine ⟨n + idx a + 1,fun j e => ?_⟩
        rcases List.mem_cons.mp e with rfl|k
        · omega
        · have := h j k; omega
    obtain ⟨n,h⟩ := bound xs
    exact ⟨n,fun j k => Nat.ne_of_lt (h j k)⟩
  obtain ⟨i,missing⟩ := fresh (List.finRange m)
  have omitted (j) := missing j (List.mem_finRange _)
  let D := fun j => j = i
  refine ⟨_,_,W.visible D (· ≠ i),W.visible D (fun _ => True),?_,?_⟩
  · intro j Q
    by_cases e : fails j i
    · have u := d j ⟨i,e⟩
      exact iff_of_false (fun s => omitted j (W.outside s _ u))
        (fun s => omitted j (W.outside s _ u))
    · rw [W.redundant (gen j) D i e]
  · obtain ⟨k,Q,yes,s,h,no⟩ := W.missing_reply D
    exact ⟨k,Q,yes i rfl,fun e => no ((sat_iff h _).mp e)⟩


/-- A fixed family that reflects all common contracts must cover the
power set of the naturals. The code is concrete: record failures of
each tested program at the indicated empty-heap sources. Even a
countable, nonempty set of reference collections is enough for the
lower bound. -/
theorem covers_subsets {I : Type} (f : I → Comp Loc) (gen : ∀ j, Prog (f j))
    (full : let r := (Group.one W.x).union (Group.one W.y)
      ∀ (X : Nat → Collect Loc) Y, (∀ n, Sees (X n) r) → Sees Y r →
        (∀ j Q, (∀ n, Sat (observe (extend (f j) (X n))) Q) →
          Sat (observe (extend (f j) Y)) Q) →
        ∀ (k : Var → Expr Loc) Q, (∀ n, Sat (observe (extend (fromInput k) (X n))) Q) →
          Sat (observe (extend (fromInput k) Y)) Q) :
    ∀ U : Nat → Prop, ∃ j, ∀ n, f j W.x (W.d (n+2)) none ↔ U n := by
  classical
  intro U
  let D : Nat → Prop := fun n => match n with | 0 => True | k+1 => U k
  have ne : D 0 := trivial
  let X := fun (n : Nat) => W.inputs D (fun j => j ≠ (if D n then n else 0))
  let Y := W.inputs D (fun _ => True)
  have any {g : Comp Loc} {P : Ctx Loc} :
      (∀ n, Sat (observe (extend g (X n))) P) ↔
      ∀ n, D n → Sat (observe (extend g (W.inputs D (· ≠ n)))) P := by
    constructor
    · intro h i d
      have k := h i; unfold X at k; rw [ite_eq_left d] at k; exact k
    · intro h n
      unfold X; split
      · exact h _ ‹D n›
      · exact h _ ne
  obtain ⟨k,Q,yes,s,m,no⟩ := W.missing_reply D
  apply Classical.byContradiction; intro absent
  apply no
  apply (sat_iff m Q).mp
  refine full X Y (fun _ => W.visible ..) (W.visible ..) ?_ k Q (any.mpr yes)
  intro j P h
  apply Classical.byContradiction; intro fail
  have eq := W.necessary_failures (gen j) ⟨0,ne⟩ (any.mp h) fail
  exact absent ⟨j,fun n => eq (n+1)⟩

/-- Explicit diagonal, using only a sequence of reference collections. -/
theorem countable_misses (f : Nat → Comp Loc) (gen : ∀ j, Prog (f j)) :
    let r := (Group.one W.x).union (Group.one W.y)
    ∃ (X : Nat → Collect Loc) (Y : Collect Loc), (∀ n, Sees (X n) r) ∧ Sees Y r ∧
      (∀ j Q, (∀ n, Sat (observe (extend (f j) (X n))) Q) →
        Sat (observe (extend (f j) Y)) Q) ∧
      ∃ (k : Var → Expr Loc) (Q : Ctx Loc),
        (∀ n, Sat (observe (extend (fromInput k) (X n))) Q) ∧
        ¬ Sat (observe (extend (fromInput k) Y)) Q := by
  intro r
  apply Classical.byContradiction; intro h
  have all := W.covers_subsets f gen
  have diagonal : ∃ j, ∀ n, f j W.x (W.d (n+2)) none ↔ ¬ f n W.x (W.d (n+2)) none := by
    apply all
    intro _ X Y legal v t k Q a
    exact Classical.byContradiction fun u => h ⟨X,Y,legal,v,t,k,Q,a,u⟩
  obtain ⟨i,e⟩ := diagonal
  exact iff_not_self (e i)

end
end CSL.HeapLang.TwoRows
