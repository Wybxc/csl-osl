import CSL.CommandAuditOpening
import CSL.CommandLogRange
import CSL.CommandVetoProduct

/-! For sharpness, install one address outside the three ports.
Only the response at the cleared heap matters, and the final root
write records a decision without retaining the temporary cell. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r d t : Loc} {v : Bool}
  {k : Int} {h : Heap Loc}

private theorem finish_log (qt : q ≠ t) (qd : q ≠ d) (dt : d ≠ t)
    (w : Value Loc) (v : Bool) (a : Allocator Loc) (g : Heap Loc) :
    let z := Value.loc d
    let T := Heap.cell t (.unit : Value Loc)
    let D := Heap.cell d (.loc t)
    [cmd| free(*z) ;; *z := #(Value.bool v)] (((Heap.cell q w).join T).join D) a (some g) ↔
      g = (Heap.cell q w).join (Heap.cell d (.bool v)) := by
  intro z T D
  let H := (Heap.cell q w).join (Heap.cell d (.bool v))
  have cut := cell_disjoint qd w (.bool v)
  have ok : hsep (pt (.loc q) w) (pt z (.bool v)) H :=
    ⟨_,_,cut,rfl,by simp,by simp [z]⟩
  have step := close_frame z (.bool v) (Upper (Atom (pt (.loc q) w)))
  rw [resource_upper_atom,resource_upper_atom] at step
  have first : hsep (pt (.loc q) w) (statusSlot d) (((Heap.cell q w).join T).join D) := by
    rw [Heap.join_assoc]
    have sep := (Heap.disj_join ..).mpr
      ⟨cell_disjoint qt w .unit,cell_disjoint qd w (.loc t)⟩
    exact ⟨_,_,sep,rfl,by simp,t,D,T,cell_disjoint dt _ _,Heap.join_comm
      (cell_disjoint dt.symm _ _),by simp [D],.unit,by simp [T]⟩
  obtain ⟨u,o,m⟩ := step.test a _ (upper_atom.mpr (by rintro _ rfl; exact first))
  refine (o.mem _).trans ⟨fun i => cell_unique _ _ (pt_unique _ _) (upper_atom.mp m i) ok,?_⟩
  rintro rfl
  exact (upper_unique (cell_unique _ _ (pt_unique _ _)) m _).mpr ok

theorem marked_exit (qt : q ≠ t) (qd : q ≠ d) (dt : d ≠ t)
    (m : hsep (decision (.loc q) (.loc r) k v)
      (hsep (pt (.loc t) .unit) (pt (.loc d) (.loc t))) h)
    (a : Allocator Loc) (g : Heap Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let T := Heap.cell t (.unit : Value Loc)
    let D := Heap.cell d (.loc t)
    let base := ((Heap.cell q .unit).join T).join D
    keepDecision x y z h a (some g) ↔
      ∃ b, a.offers base b ∧ ∃ j, a.offers base j ∧
        g = (Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)).join
          (Heap.cell d (.bool v)) := by
  intro x y z T D base
  obtain ⟨u,f,cut,rfl,i,j⟩ := m
  have layout : hsep (hsep (releasable x y) (pt (.loc t) .unit))
      (pt z (.loc t)) (u.join f) := by
    rw [hsep_assoc]
    exact ⟨_,_,cut,rfl,decision_releasable _ _ _ _ i,j⟩
  have read : load (val x) (u.join f) = some (.bool v) :=
    Heap.join_owned (show u.get q = some (.bool v) from load_cell i)
  let send := logTo x y (load (val z))
  let finish := [cmd| free(*z) ;; *z := #(Value.bool v)]
  have use : keepDecision x y z (u.join f) = (send ;; finish) (u.join f) := by
    unfold keepDecision
    rw [branch,read]
    cases v <;> rfl
  have dis : ((Heap.cell q .unit).join T).disj D :=
    ((Heap.disj_join ..).mpr ⟨cell_disjoint qd.symm _ _,cell_disjoint dt _ _⟩).symm
  have run (o) : send (u.join f) a o ↔ ∃ b, a.offers base b ∧ ∃ j, a.offers base j ∧
      o = some (((Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)).join T).join D) := by
    apply (log_installed_eval layout a o).trans
    rw [Allocator.down_offers a dis]
  rw [use,seq,extend_apply,Outcome.normal]
  constructor
  · rintro ⟨l,i,p⟩
    obtain ⟨b,w,j,n,e⟩ := (run _).mp i
    rw [Option.some.inj e] at p
    exact ⟨b,w,j,n,(finish_log qt qd dt _ v a g).mp p⟩
  · rintro ⟨b,w,j,n,e⟩
    exact ⟨_,(run _).mpr ⟨b,w,j,n,rfl⟩,(finish_log qt qd dt _ v a g).mpr e⟩

/-- For one fixed input column, give exactly the requested group
of marked logs. The producing command can have any implementation
satisfying its ordinary single-class contract. -/
theorem realize_column {F : HProp Loc} {c : Cmd Loc} {u : Group (Heap Loc)}
    (qr : q ≠ r) (qt : q ≠ t) (qd : q ≠ d) (rt : r ≠ t) (rd : r ≠ d) (dt : d ≠ t)
    (made : Program c) (unique : ∀ ⦃i j⦄, F i → F j → i = j)
    (call : Triple (Atom F) c (Atom (decision (.loc q) (.loc r) k v)))
    (first : hsep F (hsep (pt (.loc t) .unit) (pt (.loc d) (.loc t))) h)
    (post : Resource (pt (.loc d) (.bool v)) (retryOutcomes (.loc q)) u) :
    let code := c ;; keepDecision (.loc q) (.loc r) (.loc d)
    ∃ A : Allocator Loc → Prop, (∃ a, A a) ∧ ∀ g, u.has g ↔
      ∃ a, A a ∧ code h a (some g) := by
  intro code
  let T := Heap.cell t (.unit : Value Loc)
  let D := Heap.cell d (.loc t)
  let W := hsep (pt (.loc t) .unit) (pt (.loc d) (.loc t))
  let base := ((Heap.cell q .unit).join T).join D
  have spare : base.get r = none := by
    simp [base,T,D,Heap.cell,Heap.get_other _ _ qr.symm,
      Heap.get_other _ _ rt,Heap.get_other _ _ rd]
  have step := frame ((call.strengthen (upper_unique unique)).weaken
    (fun s m => (show Upper (Atom (decision (.loc q) (.loc r) k v)) s from
      ⟨s,Group.incl_refl _,m⟩))) made W
  rw [resource_upper_atom,resource_upper_atom] at step
  obtain ⟨s,m,cover,give⟩ := post
  obtain ⟨A,flags⟩ := retry_offers spare m
  obtain ⟨l,i⟩ := s.live
  obtain ⟨a,i,_⟩ := (flags l).mp i
  refine ⟨A,⟨a,i⟩,?_⟩
  intro g
  constructor
  · intro hit
    obtain ⟨j,f,_,rfl,vj,mark⟩ := cover _ hit
    rw [pt_loc] at mark
    subst f
    obtain ⟨a,p,b,w,l,n,rfl⟩ := (flags _).mp vj
    obtain ⟨u,out,ok⟩ := step.test a _ (upper_atom.mpr (by rintro _ rfl; exact first))
    obtain ⟨g,j⟩ := u.live
    refine ⟨a,p,?_⟩
    unfold code
    rw [seq,extend_apply,Outcome.normal]
    exact ⟨g,(out.mem g).mpr j,
      (marked_exit qt qd dt (upper_atom.mp ok j) a _).mpr ⟨b,w,l,n,rfl⟩⟩
  · rintro ⟨a,p,j⟩
    obtain ⟨u,out,ok⟩ := step.test a _ (upper_atom.mpr (by rintro _ rfl; exact first))
    unfold code at j
    rw [seq,extend_apply,Outcome.normal] at j
    obtain ⟨g,i,e⟩ := j
    obtain ⟨b,w,l,n,rfl⟩ := (marked_exit qt qd dt (upper_atom.mp ok ((out.mem g).mp i)) a _).mp e
    obtain ⟨f,_,mark,m⟩ := give _ ((flags _).mpr ⟨a,p,b,w,l,n,rfl⟩)
    rw [pt_loc] at mark
    rwa [mark] at m

end
end CSL.Cmd.Settlement
