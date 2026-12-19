import CSL.CommandTemporary
import CSL.CommandTransport

/-! Move one working cell to a fresh location without splitting a
contract into per-location contracts. The hidden policy is reindexed
separately for each real offer. The library sees a single input group. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {ι : Fin n → Loc}
  {lib : (Fin n → Loc) → Cmd Loc} {k : Cmd Loc} {p b : Loc}
  {h g : Heap Loc} {a : Allocator Loc} {w : Value Loc}
  {P Q : HCtx Loc}

/-- Every stored address, including any inside a pair, points to an
occupied cell other than p. The key p itself may be live or absent.
The other keys can vary between executions and across the call. -/
def refsInside (p : Loc) : HProp Loc := fun h =>
  ∀ x v, h.get x = some v → ∀ j : Loc → Loc,
    (∀ q, q ≠ p → h.get q ≠ none → j q = q) → v.mapLoc j = v

theorem refsInside.of_literals (p : Loc) (m : ∀ x v, h.get x = some v → Literal v) :
    refsInside p h := fun x v t j _ => (m x v t).mapLoc j

private def exchange (p b : Loc) := Permutation.ofInvolution (HeapLang.swap p b)

omit [InfiniteLoc Loc] in
private theorem fixed {x : Loc} (l : x ≠ p) (r : x ≠ b) :
    (exchange p b).loc x = x := by
  simp [exchange,HeapLang.swap,l,r]

private theorem swap_heap (ok : refsInside p h) (free : h.get b = none) (ne : b ≠ p) :
    (exchange p b).heap h = (h.put b (h.get p)).put p none := by
  let s := exchange p b
  have pb : s.loc p = b := HeapLang.swap_left p b
  have bp : s.loc b = p := by simp [s,exchange,HeapLang.swap,ne]
  have same (x : Loc) : (h.get x).map s.act = h.get x := by
    cases e : h.get x with
    | none => rfl
    | some v =>
      exact congrArg some (ok x v e s.loc (fun q m u =>
        fixed m (by rintro rfl; contradiction)))
  apply Heap.ext
  intro x
  change (s.heap h).get x = _
  by_cases l : x = p
  · subst x
    rw [Heap.get_put,← bp,s.get,free]; rfl
  rw [Heap.get_other _ _ l]
  by_cases r : x = b
  · subst x
    rw [Heap.get_put,← pb,s.get,same]
  rw [Heap.get_other _ _ r]
  have step := (s.get h x).trans (same x)
  rwa [show s.loc x = x from fixed l r] at step

private theorem right_cell (m : g.get p = none) (v : Value Loc) :
    g.join (Heap.cell p v) = g.put p (some v) := by
  rw [Heap.cell,Heap.join_comm ((Heap.emp_disj g).put m (some v)).symm]
  simpa using (Heap.put_join (h := Heap.emp) m (some v)).symm

/-- The descriptor belongs to the caller. First remove it from the
policy used for the callee, then exchange the two identities. -/
private def original (p b : Loc) (a : Allocator Loc) :=
  (exchange p b).inv.policy (a.down (Heap.cell p (.loc b)))


private theorem relocated {i : Fin n} (src : Source lib)
    (via : agrees (Heap.cell (ι i) (.loc b))
      (lib (fun j => if j = i then b else ι j)) k)
    (ports : ∀ j, j ≠ i → ι j ≠ ι i ∧ h.get (ι j) ≠ none)
    (refs : refsInside (ι i) h) (hit : h.get (ι i) = some w)
    (offer : a.offers h b) (safe : ¬ lib ι h (original (ι i) b a) none)
    (post : ∀ g, lib ι h (original (ι i) b a) (some g) → refsInside (ι i) g) :
    (∀ g, lib ι h (original (ι i) b a) (some g) → g.get b = none) ∧
    ∀ z, k ((h.put b (some w)).put (ι i) (some (.loc b))) a z ↔
      ∃ g, lib ι h (original (ι i) b a) (some g) ∧ g.get b = none ∧
        z = some ((g.put b (g.get (ι i))).put (ι i) (some (.loc b))) := by
  let p := ι i
  let s := exchange p b
  let f := Heap.cell p (.loc b)
  let θ (j) := if j = i then b else ι j
  have miss := a.clear offer
  have ne : b ≠ p := by rintro rfl; exact absurd (hit.symm.trans miss) (by simp)
  have wire : s.loc ∘ ι = θ := by
    funext j
    by_cases t : j = i
    · subst j
      exact (HeapLang.swap_left p b).trans (ite_eq_left rfl).symm
    · exact (fixed (ports j t).1 (by
        intro e; exact (ports j t).2 (e.symm ▸ miss))).trans (ite_eq_right t).symm
  have transport (o) :
      lib ι h (original p b a) o ↔ lib θ (s.heap h) (a.down f) (o.map s.heap) := by
    have eq := src.permute s ι h (s.inv.policy (a.down f)) o
    rwa [wire,s.redo_policy] at eq
  have ok : ¬ lib θ (s.heap h) (a.down f) none := fun e => safe ((transport none).mpr e)
  have free : (s.heap h).get p = none := by rw [swap_heap refs miss ne,Heap.get_put]
  have d : (s.heap h).disj f := ((Heap.emp_disj _).put free _).symm
  have start : (s.heap h).join f = (h.put b (some w)).put p (some (.loc b)) := by
    rw [right_cell free,swap_heap refs miss ne,hit,Heap.put_put]
  have sim := (src.program θ).simulates a _ f d ok
  have endHeap (g) (m : lib ι h (original p b a) (some g)) :
      g.get b = none ∧ (s.heap g).join f = (g.put b (g.get p)).put p (some (.loc b)) := by
    have sep := sim.1 (g := s.heap g) ((transport (some g)).mp m)
    have unused : (s.heap g).get p = none := (sep p).resolve_right (by simp [f])
    have bp : s.loc b = p := by simp [s,exchange,HeapLang.swap,ne]
    have gone : g.get b = none := by
      rw [← bp,s.get] at unused
      simpa using unused
    refine ⟨gone,?_⟩
    rw [right_cell unused,swap_heap (post _ m) gone ne,Heap.put_put]
  refine ⟨fun g run => (endHeap g run).1,?_⟩
  intro z
  rw [← start,via _ a d ok,sim.2]
  constructor
  · rintro ⟨x,u,rfl⟩
    have m := (transport (some (s.inv.heap x))).mpr (by simpa using u)
    obtain ⟨clear,eq⟩ := endHeap _ m
    rw [s.redo_heap] at eq
    exact ⟨_,m,clear,congrArg some eq⟩
  · rintro ⟨g,m,_,rfl⟩
    exact ⟨s.heap g,(transport (some g)).mp m,congrArg some (endHeap g m).2.symm⟩


/-- A joint contract is used just once, with no requirement on any
individual input or address fiber. The last command has to reconstruct
the required output from the actual descriptor and relocated result.
Its obligation is only for genuine occupied or vacant output shapes. -/
theorem Source.relocate {i : Fin n} {finish : Cmd Loc} {R : HCtx Loc}
    (src : Source lib)
    (via : ∀ b, agrees (Heap.cell (ι i) (.loc b))
      (lib (fun j => if j = i then b else ι j)) k)
    (t : Triple P (lib ι) Q)
    (entry : P ⊢ᶜ Upper (Atom (fun h =>
      h.get (ι i) ≠ none ∧ refsInside (ι i) h ∧
      ∀ j, j ≠ i → ι j ≠ ι i ∧ h.get (ι j) ≠ none)))
    (exit : Q ⊢ᶜ Upper (Atom (refsInside (ι i))))
    (result : Heap Loc → Heap Loc)
    (clean : ∀ ⦃s⦄, Q s → ∀ ⦃g⦄, s.has g → ∀ b, b ≠ ι i → g.get b = none →
      ∀ a z, finish ((g.put b (g.get (ι i))).put (ι i) (some (.loc b))) a z ↔
        z = some (result g))
    (post : ∀ ⦃s⦄, Q s → R (s.image result)) :
    let p := Value.loc (ι i)
    Triple P [cmd| *p := alloc(*p) ;; {k} ;; {finish}] R := by
  intro port
  rintro X ⟨r,obs,m⟩
  let p := ι i
  let Y : Collect Loc (Heap Loc) := fun δ z =>
    ∃ a h b, X a (some h) ∧ a.offers h b ∧ δ = original p b a ∧ z = some h
  have view : Sees Y r := by
    constructor
    · rintro ⟨_,_,_,_,_,_,_,bad⟩; contradiction
    intro h
    constructor
    · rintro ⟨_,_,_,_,x,_,_,eq⟩
      cases Option.some.inj eq
      exact seen obs x
    · intro u
      obtain ⟨a,x⟩ := origin obs u
      obtain ⟨b,o⟩ := a.ready h
      exact ⟨_,a,h,b,x,o,rfl,rfl⟩
  obtain ⟨s,outs,q⟩ := t.run view m
  have step (a h) (x : X a (some h)) (z) :
      [cmd| *port := alloc(*port) ;; {k} ;; {finish}] h a z ↔
        ∃ b, a.offers h b ∧ ∃ g, lib ι h (original p b a) (some g) ∧ z = some (result g) := by
    obtain ⟨alive,refs,ports⟩ := upper_atom.mp (entry m) (seen obs x)
    obtain ⟨v,read⟩ := Option.ne_none_iff_exists'.mp alive
    have one (b) (o : a.offers h b) :
        (k ;; finish) ((h.put b (some v)).put p (some (.loc b))) a z ↔
          ∃ g, lib ι h (original p b a) (some g) ∧ z = some (result g) := by
      have y : Y (original p b a) (some h) := ⟨a,h,b,x,o,rfl,rfl⟩
      have member g (run : lib ι h (original p b a) (some g)) : s.has g :=
        (exit_iff outs g).mpr ⟨_,_,y,run⟩
      have ne : b ≠ p := by rintro rfl; exact alive (a.clear o)
      obtain ⟨away,eq⟩ := relocated src (via b) ports refs read o (step_safe outs y)
        (fun g run => upper_atom.mp (exit q) (member g run))
      rw [CSL.seq,extend_apply,Outcome.bind_mem]
      constructor
      · rintro (⟨_,fault⟩|⟨l,go,done⟩)
        · obtain ⟨_,_,_,bad⟩ := (eq none).mp fault
          contradiction
        obtain ⟨g,run,free,e⟩ := (eq (some l)).mp go
        cases Option.some.inj e
        exact ⟨g,run,(clean q (member g run) b ne free a z).mp done⟩
      · rintro ⟨g,run,rfl⟩
        have free := away g run
        exact .inr ⟨_,(eq _).mpr ⟨g,run,free,rfl⟩,
          (clean q (member g run) b ne free a _).mpr rfl⟩
    rw [CSL.seq,extend_apply,Outcome.bind_mem]
    have get : load (val port) h = some v := read
    simp only [Cmd.alloc,get,show slot (val port) h = some p from slot_val p read]
    constructor
    · rintro (⟨_,_,_,bad⟩|⟨_,⟨b,o,e⟩,f⟩)
      · contradiction
      cases Option.some.inj e
      exact ⟨b,o,(one b o).mp f⟩
    · rintro ⟨b,o,u⟩
      exact .inr ⟨_,⟨b,o,rfl⟩,(one b o).mpr u⟩
  refine ⟨_,sees_extend obs ?_ ?_,post q⟩
  · intro a h x bad
    obtain ⟨_,_,_,_,e⟩ := (step a h x none).mp bad
    contradiction
  · intro l
    constructor
    · rintro ⟨g,u,rfl⟩
      obtain ⟨δ,h,⟨a,x,b,m,o,rfl,e⟩,run⟩ := (exit_iff outs g).mp u
      have hx := Option.some.inj e
      subst h
      exact ⟨a,x,m,(step _ _ m _).mpr ⟨b,o,g,run,rfl⟩⟩
    · rintro ⟨a,h,x,v⟩
      obtain ⟨b,o,g,u,e⟩ := (step _ _ x _).mp v
      exact ⟨g,(exit_iff outs _).mpr ⟨_,_,⟨a,h,b,x,o,rfl,rfl⟩,u⟩,Option.some.inj e⟩


/-- Consuming a temporary working cell restores the descriptor to a
fixed value and leaves the entire joint output contract intact.
A source implementation also needs a legal operand for the reset. -/
theorem Source.temporary_joint {i : Fin n} (src : Source lib)
    (via : ∀ b, agrees (Heap.cell (ι i) (.loc b))
      (lib (fun j => if j = i then b else ι j)) k)
    (t : Triple P (lib ι) Q)
    (entry : P ⊢ᶜ Upper (Atom (fun h =>
      h.get (ι i) ≠ none ∧ refsInside (ι i) h ∧
      ∀ j, j ≠ i → ι j ≠ ι i ∧ h.get (ι j) ≠ none)))
    (exit : Q ⊢ᶜ Upper (Atom (fun g => g.get (ι i) = none ∧ refsInside (ι i) g)))
    (u : Value Loc) :
    let p := Value.loc (ι i)
    Triple P [cmd| *p := alloc(*p) ;; {k} ;; *p := u] (Resource (pt p u) Q) := by
  intro p
  apply src.relocate via t entry _ (fun g => g.put (ι i) (some u))
  · intro s q g m b _ free a z
    rw [(upper_atom.mp (exit q) m).1,Heap.put_same free]
    simp [Cmd.store,p,val,slot]
  · intro s q
    have clear g (m : s.has g) := (upper_atom.mp (exit q) m).1
    have cut g (m : s.has g) : g.disj (Heap.cell (ι i) u) :=
      ((Heap.emp_disj g).put (clear g m) _).symm
    refine ⟨s,q,?_,?_⟩
    · rintro _ ⟨g,m,rfl⟩
      exact ⟨_,_,cut g m,(right_cell (clear g m) u).symm,m,_,rfl,rfl⟩
    · intro g m
      exact ⟨_,cut g m,⟨_,rfl,rfl⟩,g,m,right_cell (clear g m) u⟩
  · intro s q
    exact upper_atom.mpr fun _ m => (upper_atom.mp (exit q) m).2

end
end CSL.Cmd
