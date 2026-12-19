import CSL.CommandReviewTest
import CSL.CommandUnframe

/-! Infer a library requirement that does not mention the caller's
status slot. The library interface may have other entries. It may
allocate the very address used by that slot in a standalone run. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
  {s : Group (Heap Loc)} {h : Heap Loc}

theorem review_beside (qt : q ≠ t) (rt : r ≠ t) (ι : Fin n → Loc)
    (ports : ∀ i, ι i ≠ t) (k : Int) :
    ∃ e : Embedding Loc, e.loc q = q ∧ e.loc ∘ ι = ι ∧
      e.heap (Heap.cell q .unit) = (Heap.cell q .unit).join (Heap.cell t .unit) ∧
      ∀ s, reviews (.loc q) (.loc r) k s →
        Resource (pt (.loc t) .unit) (reviews (.loc q) (.loc r) k) (s.image e.heap) := by
  let xs := q :: r :: List.ofFn ι
  let f := Heap.cell t (.unit : Value Loc)
  have Q : q ∈ xs := by simp [xs]
  have R : r ∈ xs := by simp [xs]
  have N (i) : ι i ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have clear (p) (m : p ∈ xs) : f.get p = none := by
    apply Heap.get_other
    rintro rfl
    simp only [xs,List.mem_cons,List.mem_ofFn] at m
    rcases m with e|e|⟨i,e⟩
    · exact qt e.symm
    · exact rt e.symm
    · exact ports i e
  obtain ⟨e,fix,place,_⟩ := Embedding.beside xs f clear
  refine ⟨e,fix _ Q,funext (fun i => fix _ (N i)),place _ (within.cell Q .unit (by simp)),?_⟩
  intro s m
  have bounded : ∀ h, s.has h → within xs h := by
    obtain ⟨_,_,rfl,a,u⟩ := plus_iff.mp m
    obtain ⟨_,_,rfl,y,b⟩ := plus_iff.mp u
    rintro h (i|i|i)
    · exact within.cell Q .unit ((a _).mp i)
    · obtain ⟨_,_,_,rfl,l,j⟩ := (y _).mp i
      exact (within.cell Q (.int _) l).join (within.cell R (.int _) j)
    · exact within.cell Q (.int _) ((b _).mp i)
  refine ⟨s,m,?_,?_⟩
  · rintro _ ⟨h,i,rfl⟩
    exact ⟨h,f,(bounded h i).disjoint clear,place h (bounded h i),i,by simp [f]⟩
  · intro h i
    exact ⟨f,(bounded h i).disjoint clear,by simp [f],h,i,(place h (bounded h i)).symm⟩

/-- Only the status bit has to be read back. The earlier result
contract already determines ownership and every other field. -/
theorem reflect_decision {e : Embedding Loc} (fix : e.loc q = q)
    (both : Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false)) s)
    (i : s.has h) {v : Bool}
    (hit : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) (e.heap h)) :
    decision (.loc q) (.loc r) k v h := by
  obtain ⟨u,d⟩ := (decision_cases both _).mp i
  obtain ⟨_,_,_,eq,yes,_⟩ := hit
  have a : (e.heap h).get q = some (.bool v) := eq.symm ▸ Heap.join_owned (load_cell yes)
  have j : h.get q = some (.bool u) := load_cell d
  have b := e.get h q
  rw [fix,a,j] at b
  cases Value.bool.inj (Option.some.inj b)
  exact d


private theorem check_decisions {c : Cmd Loc}
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let F := fun h => ∃ v, decision (.loc q) (.loc r) k v h
    Triple (Upper (reviews (.loc q) (.loc r) k)) (either c Cmd.skip) (Cond F (Atom F)) ↔
      ∀ s, reviews (.loc q) (.loc r) k s → ∀ h, s.has h → ∀ a g,
        c h a (some g) → ∀ y, F y → c h a (some y) := by
  intro F
  let x := Value.loc q
  let y := Value.loc r
  have bound : Triple (reviews x y k) c (Upper (Atom F)) :=
    all.weaken (fun _ m => upper_atom.mpr (fun h i => (decision_cases m h).mp i))
  have other : Triple (Upper (reviews x y k)) Cmd.skip (Upper (Atom (fun h => ¬ F h))) := by
    apply (skip_spec _).weaken
    rintro _ ⟨s,sub,m⟩
    apply upper_atom.mpr
    rintro _ i ⟨v,d⟩
    exact review_disjoint m (sub i) v (load_cell d)
  exact optional_atom bound other

/-- The standalone check is sufficient with any wiring.
The restriction on ports is used only to recover the converse. -/
theorem local_issue {c : Cmd Loc} (qt : q ≠ t) (made : Program c)
    (all : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let F := fun h => ∃ v, decision x y k v h
    Triple (Upper (reviews x y k)) (either c Cmd.skip) (Cond F (Atom F)) →
      Triple (Resource (pt z .unit) (reviews x y k)) (c ;; (stamp x y ;; publish x z))
        (issued x z) := by
  intro x y z F test
  have full := (check_decisions all).mp test
  apply (issued_iff qt (frame all made _)).mpr
  rintro s ⟨u,p,cover,_⟩ h i a g run v
  obtain ⟨l,f,dis,rfl,j,kf⟩ := cover h i
  obtain ⟨_,obs,m⟩ := all.run (spread_sees _) p
  have safe := step_safe obs (a := a.down f) (x := l) ⟨l,j,rfl⟩
  have sim := made.simulates a l f dis safe
  obtain ⟨w,o,_⟩ := (sim.2 _).mp run
  obtain ⟨y,_,dy⟩ := decision_present m v
  have ans := full u p l j (a.down f) w o y ⟨v,dy⟩
  exact ⟨_,(sim.2 _).mpr ⟨y,ans,rfl⟩,y,f,sim.1 ans,rfl,dy,kf⟩

/-- For a library not given access to t, the necessary and sufficient
test has no t in it. The test runs on any nonempty part of the review
group. Its nonempty decision slice must be the complete decision set. -/
theorem local_issue_iff (src : Source lib) (ι : Fin n → Loc)
    (qt : q ≠ t) (rt : r ≠ t) (ports : ∀ i, ι i ≠ t)
    (all : Triple (reviews (.loc q) (.loc r) k) (lib ι)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let F := fun h => ∃ v, decision x y k v h
    Triple (Resource (pt z .unit) (reviews x y k)) (lib ι ;; (stamp x y ;; publish x z))
        (issued x z) ↔
      Triple (Upper (reviews x y k)) (either (lib ι) Cmd.skip) (Cond F (Atom F)) := by
  intro x y z F
  refine ⟨?_,local_issue qt (src.program ι) all⟩
  intro client
  have both := (issued_iff qt (frame all (src.program ι) _)).mp client
  apply (check_decisions all).mpr
  intro u p h i a g run j f
  obtain ⟨e,fix,wire,_,framed⟩ := review_beside qt rt ι ports k
  have move := src.embed e ι
  rw [wire] at move
  have hit := (move h a (some (e.heap g))).mpr ⟨some g,run,rfl⟩
  obtain ⟨v,d⟩ := f
  obtain ⟨_,answer,ok⟩ := both _ (framed u p) _ ⟨h,i,rfl⟩ _ _ hit v
  obtain ⟨(_|w),o,eq⟩ := (move h a _).mp answer
  · cases eq
  cases Option.some.inj eq
  obtain ⟨_,obs,m⟩ := all.run (spread_sees _) p
  have t : decision x y k v w :=
    reflect_decision fix m ((exit_iff obs w).mpr ⟨a,h,⟨h,i,rfl⟩,o⟩) ok
  exact decision_one t d ▸ o

end
end CSL.Cmd.Settlement
