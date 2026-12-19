import CSL.Quota
import CSL.Gate

/-! How much of a filter is specified by the whole-slice contract?
One passing row alone and in pairs with rejected rows suffices to
test each obligation. Rejected rows can duplicate the sole passing row
if there is only one such row in the entire domain. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc}
  {safe keep : Value Loc → HProp Loc} {x y : Row Loc}

/-- A pair test limits every outcome of either contributor, including
faults. It does not require either contributor to terminate alone. -/
private theorem only_result (t : Triple (Plus (AtRow x) (AtRow y)) c (AtRow y))
    (a : Allocator Loc) (z) (u : c x a z) : z = some y := by
  let r := (Group.one x).union (Group.one y)
  have p : Plus (AtRow x) (AtRow y) r :=
    plus_iff.mpr ⟨_,_,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  obtain ⟨s,h,g⟩ := t.run (spread_sees r) p
  have m : spread r a (some x) := ⟨x,.inl rfl,rfl⟩
  cases z with
  | none => exact (step_safe h m u).elim
  | some w =>
    have e : w = y := (g w).mp ((exit_iff h w).mpr ⟨_,_,m,u⟩)
    rw [e]

/-- Only one- and two-row ordinary triples are needed. The statement
also covers an empty passing domain, when both sides hold vacuously. -/
theorem filter_tests_iff :
    (∀ P, Triple (Selected safe keep P) c P) ↔
    ∀ y, row safe y → row keep y →
      Triple (AtRow y) c (AtRow y) ∧
      ∀ x, row safe x → ¬ row keep x → Triple (Plus (AtRow x) (AtRow y)) c (AtRow y) := by
  constructor
  · intro t y d e
    constructor
    · apply (t _).strengthen
      intro r h
      rw [(atRow_iff ..).mp h]
      refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨y,rfl,e⟩,?_⟩
      · rintro _ rfl; exact d
      · intro s u z
        rw [u]; change (z = y ∧ row keep z) ↔ z = y
        exact and_iff_left_of_imp (by rintro rfl; exact e)
    · intro x b n
      apply (t _).strengthen
      intro r h
      rw [plus_rows] at h
      refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨y,(h _).mpr (.inr rfl),e⟩,?_⟩
      · intro z u; rcases (h z).mp u with rfl|rfl
        · exact b
        · exact d
      · intro s u z
        rw [u,h]
        change ((z = x ∨ z = y) ∧ row keep z) ↔ z = y
        constructor
        · rintro ⟨rfl|rfl,k⟩
          · contradiction
          · rfl
        · rintro rfl; exact ⟨.inr rfl,e⟩
  · rintro t P X ⟨r,h,b,m,u⟩
    obtain ⟨s,g,p,_⟩ := cond_hit u m
    obtain ⟨y,hy⟩ := s.live
    obtain ⟨dy,ey⟩ := (g y).mp hy
    have dom := upper_atom.mp b
    have covers (x) (hx : r.has x) (a : Allocator Loc) (z) (run : c x a z) :
        ∃ w, z = some w ∧ s.has w := by
      by_cases k : row keep x
      · exact ⟨x,((t x (dom hx) k).1.at_point a z).mp run,(g x).mpr ⟨hx,k⟩⟩
      · exact ⟨y,only_result ((t y (dom dy) ey).2 x (dom hx) k) a z run,hy⟩
    refine ⟨s,sees_extend h ?_ ?_,p⟩
    · intro a x hx bad
      obtain ⟨_,impossible,_⟩ := covers x (seen h hx) a _ bad
      contradiction
    · intro z
      constructor
      · intro hz
        obtain ⟨d,k⟩ := (g z).mp hz
        obtain ⟨a,ha⟩ := origin h d
        exact ⟨a,z,ha,((t z (dom d) k).1.at_point a _).mpr rfl⟩
      · rintro ⟨a,x,hx,run⟩
        obtain ⟨w,eq,hw⟩ := covers x (seen h hx) a _ run
        exact Option.some.inj eq ▸ hw

/-- Two distinct possible successes suffice to force genuine silence
on rejection. They need not occur in the same client invocation. -/
theorem filter_exact_iff (two : ∃ x y, x ≠ y ∧ row safe x ∧ row keep x ∧
    row safe y ∧ row keep y) :
    (∀ P, Triple (Selected safe keep P) c P) ↔
      ∀ w, row safe w → ∀ a z, c w a z ↔ row keep w ∧ z = some w := by
  refine ⟨fun t w d a z => ?_,fun e P => Triple.selectRows P e⟩
  have tests := filter_tests_iff.mp t
  by_cases k : row keep w
  · rw [and_iff_right k]; exact (tests w d k).1.at_point a z
  obtain ⟨x,y,ne,u,v,r,s⟩ := two
  refine ⟨fun run => ?_,fun h => (k h.1).elim⟩
  have hx := only_result ((tests x u v).2 w d k) a z run
  have hy := only_result ((tests y r s).2 w d k) a z run
  exact (ne (Option.some.inj (hx.symm.trans hy))).elim

theorem Gate.Filter.eval {p : Loc} (gate : Gate.Filter p c) (x : Row Loc)
    (d : Gate.installed p x.2) (a : Allocator Loc) (z) :
    c x a z ↔ Gate.flagged p true x.2 ∧ z = some x := by
  refine (filter_exact_iff ?_).mp gate.select x d a z
  exact ⟨(.unit,Heap.cell p (.bool true)),(.bool false,Heap.cell p (.bool true)),
    by simp,⟨true,Heap.get_cell ..⟩,Heap.get_cell ..,⟨true,Heap.get_cell ..⟩,Heap.get_cell ..⟩


/-- With a unique admissible success, overwriting a rejected flag can
satisfy every whole-slice contract. This example uses a data-independent
store through an explicitly supplied address. -/
theorem overwrite_filter (p : Loc) :
    let safe := fun (v : Value Loc) h => ∃ b, (v,h) = (Value.unit,Heap.cell p (.bool b))
    let keep := fun (v : Value Loc) h => (v,h) = (Value.unit,Heap.cell p (.bool true))
    let writeTrue := HeapLang.withParam (fun flag _ => [heap| flag <- #true]) (.loc p)
    (∀ P, Triple (Selected safe keep P) writeTrue P) ∧
    ∀ a z, writeTrue (.unit,Heap.cell p (.bool false)) a z ↔
      z = some (.unit,Heap.cell p (.bool true)) := by
  intro safe keep writeTrue
  have step (b) (a : Allocator Loc) (z) :
      writeTrue (.unit,Heap.cell p (.bool b)) a z ↔ z = some (.unit,Heap.cell p (.bool true)) := by
    change (HeapLang.Raw.store (HeapLang.Raw.val (.loc p)) (HeapLang.Raw.val (.bool true))).run _ _ _ ↔ _
    rw [HeapLang.Raw.store_val,write,access_hit (Heap.get_cell ..)]
    simp [Heap.cell,Heap.put_put]
  refine ⟨filter_tests_iff.mpr ?_,step false⟩
  intro y _ e
  have eq : y = (.unit,Heap.cell p (.bool true)) := e
  subst y
  refine ⟨Triple.point (step true),?_⟩
  intro x d _
  obtain ⟨b,h⟩ := d
  have h : x = (.unit,Heap.cell p (.bool b)) := h
  subst x
  have t := (Triple.point (step b)).plus (Triple.point (step true))
  apply t.weaken
  rw [plus_rows]
  exact fun _ u z => (u z).trans or_self_iff

end
end CSL
