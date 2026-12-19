import CSL.CommandLogFootprint
import CSL.CommandBefore
import CSL.CommandUnframe

/-! Eliminate the installed workspace from the client's necessary
condition. A bound on names is chosen separately for each input.
The discarded ledger need not contain a supported value. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {q r d t : Loc} {P : HCtx Loc}
  {lib : (Fin n → Loc) → Cmd Loc}

/-- Dropping the caller's two cells from an image can recover a
ledger containing arbitrary data, including a freshly allocated name. -/
private theorem recover {s : Embedding Loc} {h : Heap Loc}
    (sq : s.loc q = q) (sr : s.loc r = r)
    (empty : s.heap Heap.emp = (Heap.cell t .unit).join (Heap.cell d (.loc t)))
    (m : hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
        (pt (.loc d) (.loc t)) (s.heap h)) :
    releasable (.loc q) (.loc r) h := by
  simp only [pt_loc] at m
  obtain ⟨_,_,_,e,⟨l,_,_,rfl,b,rfl⟩,rfl⟩ := m
  rw [Heap.join_assoc,← empty] at e
  have clear {p : Loc} (same : s.loc p = p) : (s.heap Heap.emp).get p = none := by
    have test := s.get Heap.emp p
    simpa only [same,Heap.get_emp,Option.map_none] using test
  have cell (v : Bool) : s.heap (Heap.cell q (.bool v)) =
      (Heap.cell q (.bool v)).join (s.heap Heap.emp) := by
    rw [Heap.cell,s.put,sq,← Heap.put_join (clear sq),Heap.emp_join]
    rfl
  rcases b with no|⟨w,yes⟩
  · rw [pt_loc] at no
    subst l
    exact .inl (by rw [pt_loc]; exact s.heap_inj (e.trans (cell false).symm))
  · rw [hsep_comm,cell_split r,pt_loc] at yes
    obtain ⟨_,vacant,rfl,rfl⟩ := yes
    have atR : (s.heap h).get r = some w := by rw [e]; exact Heap.join_owned (Heap.get_put ..)
    have read := s.get h r
    rw [sr,atR] at read
    obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp read.symm
    have back : h = (Heap.cell q (.bool true)).put r (some v) := by
      apply s.heap_inj
      rw [s.put,sr,Option.map_some,eq,cell,e,Heap.put_join (clear sr)]
    exact .inr ⟨v,by rw [hsep_comm]; exact (cell_split r).mpr ⟨_,vacant,by simp,back⟩⟩

/-- Choose the test address separately on each input. The names in xs
are fixed by the placement, including the visible decision address. -/
theorem place_status {xs : List Loc} {h : Heap Loc}
    (old : Value Loc) (dx : d ∉ xs) (input : within xs h) :
    ∃ f, (∃ t, old ≠ .loc t ∧ hsep (pt (.loc d) (.loc t)) (pt (.loc t) .unit) f) ∧
      h.disj f ∧ ∃ s : Embedding Loc, (∀ x ∈ xs, s.loc x = x) ∧ s.heap h = h.join f ∧
        ∃ t, t ∉ xs ∧ d ≠ t ∧
          s.heap Heap.emp = (Heap.cell t .unit).join (Heap.cell d (.loc t)) ∧
          ∀ g, (s.heap g).get d = some (.loc t) ∧ (s.heap g).get t = some .unit := by
  let avoid : List Loc := match old with | .loc b => [b] | _ => []
  obtain ⟨fresh,away,_⟩ := InfiniteLoc.distinct (d :: xs ++ avoid)
  let t := fresh 0
  have apart : t ≠ d ∧ t ∉ xs ∧ t ∉ avoid := by simpa [t] using away 0
  have a := And.intro apart.1 apart.2.1
  have diff : old ≠ .loc t := by
    intro e; subst old
    exact apart.2.2 (by simp [avoid])
  have dt : d ≠ t := a.1.symm
  let f := (Heap.cell t (.unit : Value Loc)).join (Heap.cell d (.loc t))
  have dis : (Heap.cell t (.unit : Value Loc)).disj (Heap.cell d (.loc t)) :=
    cell_disjoint a.1 _ _
  have clear : ∀ x ∈ xs, f.get x = none := by
    intro x m
    have t' : x ≠ t := by rintro rfl; exact a.2 m
    have d' : x ≠ d := by rintro rfl; exact dx m
    simp [f,Heap.cell,Heap.get_other _ _ t',Heap.get_other _ _ d']
  obtain ⟨s,fix,place,keep⟩ := Embedding.beside xs f clear
  have emp : s.heap Heap.emp = f := by
    simpa using place Heap.emp (by intro _ _ j; contradiction)
  refine ⟨f,⟨t,diff,_,_,dis.symm,Heap.join_comm dis,by simp,by simp⟩,input.disjoint clear,
    s,fix,place h input,t,a.2,dt,emp,?_⟩
  have ptr : f.get d = some (.loc t) := by
    unfold f
    rw [Heap.join_comm dis]
    exact Heap.join_owned (Heap.get_cell ..)
  have slotVal : f.get t = some .unit := Heap.join_owned (Heap.get_cell ..)
  exact fun g => ⟨keep g _ _ ptr,keep g _ _ slotVal⟩

/-- Place a single legal test slot beside each input. The test may
exclude one old address, and the exit predicate can be obtained
from the observed behaviour of different logging suffixes. -/
theorem recover_decisions {G : HProp Loc} (old : Value Loc)
    (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (test : Triple (Resource (fun f => ∃ t, old ≠ .loc t ∧
      hsep (pt (.loc d) (.loc t)) (pt (.loc t) .unit) f) P) (lib ι) (Upper (Atom G)))
    (detect : ∀ (g : Heap Loc) t, q ≠ d → q ≠ t → r ≠ d → r ≠ t → d ≠ t →
      g.get d = some (.loc t) → g.get t = some .unit → G g →
      hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
        (pt (.loc d) (.loc t)) g) :
    Triple P (lib ι) (Upper (Atom (releasable (.loc q) (.loc r)))) := by
  apply src.recover_upper ι _ test
  intro u p h v
  obtain ⟨xs,qx,rx,ports,dx,input⟩ := upper_atom.mp (room p) v
  obtain ⟨f,adm,cut,s,fix,place,t,tx,dt,emp,keep⟩ := place_status old dx input
  refine ⟨f,adm,cut,s,funext (fun i => fix _ (ports i)),place,?_⟩
  intro g proof
  have ne {x} (m : x ∈ xs) : x ≠ d ∧ x ≠ t :=
    ⟨fun e => dx (e ▸ m),fun e => tx (e ▸ m)⟩
  apply recover (fix _ qx) (fix _ rx) emp
  exact detect _ _ (ne qx).1 (ne qx).2 (ne rx).1 (ne rx).2 dt
    (keep g).1 (keep g).2 proof

/-- Observing only cleanup is sufficient to recover the standalone
contract. Different inputs may require different placements. -/
theorem routed_required (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h)))
    (test : Triple (Resource (statusSlot d) P)
      (lib ι ;; logTo (.loc q) (.loc r) (load (val (.loc d))))
      (Upper (Atom (fun h => ∃ b, cleaned q d b h)))) :
    Triple P (lib ι) (Upper (Atom (releasable (.loc q) (.loc r)))) := by
  let k := logTo (.loc q) (.loc r) (load (val (.loc d)))
  let G := fun h => ∃ a, ¬ k h a none ∧ ∀ g, k h a (some g) → ∃ b, cleaned q d b g
  have first := before_upper (F := G) test (fun _ u a _ safe all =>
    ⟨a,safe,fun g v => upper_atom.mp u (all g v)⟩)
  apply recover_decisions .unit src ι room (G := G)
  · apply first.strengthen
    apply resource_left
    rintro _ ⟨t,_,x,y,u,e,p,w⟩
    exact ⟨t,x,y,u,e,p,.unit,w⟩
  · rintro g t qd qt rd rt dt ptr val ⟨a,safe,finish⟩
    exact log_needs qr qd qt rd rt dt ptr val a safe finish

/-- Testing just the final layout, checking the stronger per-slot
contract, and checking the reviewer alone are equivalent under the
same private-descriptor hypothesis. -/
theorem routed_iff (qr : q ≠ r) (src : Source lib) (ι : Fin n → Loc)
    (room : P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι i ∈ xs) ∧ d ∉ xs ∧ within xs h))) :
    let client := lib ι ;; logTo (.loc q) (.loc r) (load (val (.loc d)))
    let check := Triple P (lib ι) (Upper (Atom (releasable (.loc q) (.loc r))))
    (Triple (Resource (statusSlot d) P) client (logsBySlot (.loc q) d) ↔ check) ∧
    (Triple (Resource (statusSlot d) P) client (Upper (Atom (fun h => ∃ t, cleaned q d t h))) ↔
      check) := by
  intro client check
  have complete : check → Triple (Resource (statusSlot d) P) client (logsBySlot (.loc q) d) :=
    routed_log d (src.program ι)
  exact ⟨⟨fun whole => routed_required qr src ι room (whole.weaken (logs_clean q d)),complete⟩,
    ⟨routed_required qr src ι room,fun localCheck => (complete localCheck).weaken (logs_clean q d)⟩⟩

end
end CSL.Cmd.Settlement
