import CSL.CommandReceiptLog

/-! A nonempty slice of actual retries must include a success.
Merely not trying is no longer a witness. The guarded contract also
specifies memory ownership on every exit. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int} {c : Cmd Loc} {P : HCtx Loc}

def retryEvidence (x z : Value Loc) : HCtx Loc :=
  let record := fun w => hsep (pt x w) (pt z .unit)
  let tried := fun h => ∃ v, record (.bool v) h
  Both (Upper (Atom (fun h => record .unit h ∨ tried h)))
    (Cond tried (Lower (Upper (Atom (record (.bool true))))))

/-- This caller disposes of the ledger without reading the balance.
An approval requires the cell but places no condition on its value. -/
def releasable (x y : Value Loc) : HProp Loc := fun h =>
  pt x (.bool false) h ∨ ∃ w, hsep (pt x (.bool true)) (pt y w) h

theorem decision_releasable (q r : Value Loc) (k : Int) (b : Bool) {h : Heap Loc}
    (m : decision q r k b h) : releasable q r h := by
  cases b
  · exact .inl (by simpa [decision,hsep_emp] using m)
  · exact .inr ⟨.int k,m⟩

/-- The first action of stamp on approval is to free r. At that
point the two executions become identical, before any allocation. -/
private theorem stamp_discard {F : HProp Loc} {h : Heap Loc} {w : Value Loc}
    (m : hsep (hsep (pt (.loc q) (.bool true)) (pt (.loc r) w)) F h) :
    ∃ g, hsep (decision (.loc q) (.loc r) 0 true) F g ∧
      stamp (.loc q) (.loc r) h = stamp (.loc q) (.loc r) g := by
  rw [hsep_comm (pt (.loc q) _),hsep_assoc,cell_split r] at m
  obtain ⟨u,away,rest,rfl⟩ := m
  have on (v : Value Loc) :
      hsep (hsep (pt (.loc q) (.bool true)) (pt (.loc r) v)) F (u.put r (some v)) := by
    rw [hsep_comm (pt (.loc q) _),hsep_assoc]
    exact cell_intro away rest
  refine ⟨_,on (.int 0),?_⟩
  funext a z
  let x := Value.loc q
  have erase (v : Value Loc) :
      stamp x (.loc r) (u.put r (some v)) a z ↔ [cmd| *x := #() ;; *x := alloc(#true)] u a z := by
    have good := on v
    rw [hsep_assoc] at good
    have bit : [operand| *x] (u.put r (some v)) = some (.bool true) := load_cell good
    have drop o : [cmd| free(#(Value.loc r))] (u.put r (some v)) a o ↔ o = some u := by
      simp [free,slot,val,Heap.put_same away]
    rw [stamp,branch,bit]
    exact seq_single _ drop z
  exact propext ((erase w).trans (erase (.int 0)).symm)

private theorem separate_slot {h : Heap Loc}
    (m : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h) : q ≠ t := by
  obtain ⟨g,f,cut,_,e,u⟩ := m
  have left : ∃ w, g.get q = some w := by
    rcases e with no|⟨w,yes⟩
    · exact ⟨_,load_one no⟩
    · exact ⟨_,load_cell yes⟩
  obtain ⟨w,j⟩ := left
  have right : f.get t = some .unit := load_one u
  rintro rfl
  simpa [right,j] using cut q

/-- A fixed allocator gives exactly the same full log for every
well-formed decision. Both offers are made on the very same heap. -/
theorem log_decision_eval {h : Heap Loc}
    (entry : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h)
    (a : Allocator Loc) (o) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let T := Heap.cell t (.unit : Value Loc)
    let base := (Heap.cell q .unit).join T
    ((stamp x y ;; publish x z) ;; logRetry x y z) h a o ↔
      ∃ b, a.offers base b ∧ ∃ j, a.offers base j ∧
        o = some ((Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)).join T) := by
  intro x y z T base
  have ok : ∃ v g, hsep (decision x y 0 v) (pt z .unit) g ∧
      stamp x y h = stamp x y g := by
    obtain ⟨g,f,d,rfl,m1,u⟩ := entry
    rcases m1 with no|⟨w,yes⟩
    · exact ⟨false,_,⟨g,f,d,rfl,by simpa [x,decision,hsep_emp] using no,u⟩,rfl⟩
    · exact ⟨true,stamp_discard (q := q) (r := r) (w := w) ⟨g,f,d,rfl,yes,u⟩⟩
  obtain ⟨v,g,d,e⟩ := ok
  have qt := separate_slot entry
  let code := (stamp x y ;; publish x z) ;; logRetry x y z
  suffices same : code h = code g by
    change code h a o ↔ _
    rw [same]
    exact log_retry_eval qt d a o
  exact congrArg (fun m => extend (logRetry x y z) (extend (publish x z) m)) e

/-- Only the decision format is needed for this suffix. One active
slot can have all approvals, another all rejections. Separation from
the slot is already part of its precondition. -/
theorem log_decisions (q r t : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit)
        (Upper (Atom (releasable x y))))
      ((stamp x y ;; publish x z) ;; logRetry x y z) (retryEvidence x z) := by
  intro x y z
  rw [resource_upper_atom]
  rintro X ⟨s,obs,m⟩
  let code := (stamp x y ;; publish x z) ;; logRetry x y z
  let T := Heap.cell t (.unit : Value Loc)
  let base := (Heap.cell q .unit).join T
  have run_iff {h} (i : s.has h) (a : Allocator Loc) (o) :
      code h a o ↔ ∃ b, a.offers base b ∧ ∃ j, a.offers base j ∧
        o = some ((Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)).join T) := by
    exact log_decision_eval (q := q) (r := r) (t := t) (upper_atom.mp m i) a o
  let result := fun g => ∃ a h, X a (some h) ∧ code h a (some g)
  have qt : q ≠ t := by
    obtain ⟨h,i⟩ := s.live
    exact separate_slot (r := r) (upper_atom.mp m i)
  have witness (w : Value Loc) : hsep (pt x w) (pt z .unit) ((Heap.cell q w).join T) :=
    ⟨_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩
  have live : ∃ g, result g := by
    obtain ⟨h,i⟩ := s.live
    obtain ⟨a,j⟩ := origin obs i
    obtain ⟨b,o⟩ := a.ready base
    exact ⟨_,a,h,j,(run_iff i a _).mpr ⟨b,o,b,o,rfl⟩⟩
  refine ⟨⟨result,live⟩,sees_extend obs ?_ (fun _ => Iff.rfl),upper_atom.mpr ?_,?_⟩
  · intro a h j bad
    obtain ⟨_,_,_,_,e⟩ := (run_iff (seen obs j) a none).mp bad
    contradiction
  · rintro g ⟨a,h,j,run⟩
    obtain ⟨_,_,_,_,e⟩ := (run_iff (seen obs j) a _).mp run
    cases Option.some.inj e
    split
    · exact .inr ⟨_,witness _⟩
    · exact .inl (witness _)
  · intro u slice
    obtain ⟨g,i⟩ := u.live
    obtain ⟨⟨a,h,j,run⟩,f,fired⟩ := (slice g).mp i
    obtain ⟨b,o,_,_,e⟩ := (run_iff (seen obs j) a _).mp run
    have firedAt : b = r := by
      by_cases yes : b = r
      · exact yes
      have flag : g.get q = some (.bool f) := load_cell fired
      rw [Option.some.inj e,ite_eq_right yes,Heap.join_owned (Heap.get_cell ..)] at flag
      cases Option.some.inj flag
    subst b
    have good : result ((Heap.cell q (.bool true)).join T) :=
      ⟨a,h,j,(run_iff (seen obs j) a _).mpr ⟨r,o,r,o,by simp [T]⟩⟩
    exact lower_upper_atom.mpr ⟨_,(slice _).mpr
      ⟨good,true,witness _⟩,witness _⟩

theorem log_hit (q r t : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit)
        (Plus (Atom (decision x y k true)) (Atom (decision x y k false))))
      ((stamp x y ;; publish x z) ;; logRetry x y z) (retryEvidence x z) := by
  intro x y z
  apply (log_decisions q r t).strengthen
  apply resource_mono
  intro s m
  apply upper_atom.mpr
  intro h i
  obtain ⟨b,u⟩ := (decision_cases m h).mp i
  exact decision_releasable _ _ _ b u

theorem log_repaired (t : Loc) (made : Program c)
    (check : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (fun f => ∃ w, pt z w f) P)
      (c ;; (store (val z) (val .unit) ;;
        ((stamp x y ;; publish x z) ;; logRetry x y z))) (retryEvidence x z) := by
  intro x y z
  exact (frame check made _).bind ((initialize_iff t .unit).mpr (log_hit q r t k))


theorem log_iff (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (made : Program c)
    (check : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) (w : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z w) (reviews x y k))
        ((c ;; (stamp x y ;; publish x z)) ;; logRetry x y z) (retryEvidence x z) ↔
      w = .unit := by
  intro x y z
  rw [seq_assoc c]
  constructor
  · intro success
    apply Classical.byContradiction
    intro diff
    obtain ⟨a,first,second⟩ := different_offers qr qt rt diff
    obtain ⟨s,p⟩ := review_group qr qt rt k w
    obtain ⟨_,out,m⟩ := (frame check made _).run (fixed_sees a s) p
    have ok := success _ ⟨s,fixed_sees a s,p⟩
    rw [extend_seq] at ok
    obtain ⟨u,obs,_,cond⟩ := ok
    have bad g (i : u.has g) : hsep (pt x (.bool false)) (pt z .unit) g := by
      obtain ⟨δ,h,j,run⟩ := (exit_iff obs g).mp i
      obtain ⟨_,stepD⟩ := framed_decision m (seen out j)
      obtain ⟨_,⟨rfl,_⟩,_⟩ := step.mp j
      obtain ⟨b,o,d,l,eq⟩ := (log_retry_eval qt stepD _ _).mp run
      have no : d ≠ r := by rintro rfl; exact second l
      rw [Option.some.inj eq,first b o,ite_eq_left rfl,decide_eq_false no]
      exact ⟨_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩
    have hit := cond u (fun g => ⟨fun i => ⟨i,false,bad g i⟩,And.left⟩)
    obtain ⟨g,i,yes⟩ := lower_upper_atom.mp hit
    have f : g.get q = some (.bool false) := load_cell (bad g i)
    have b : g.get q = some (.bool true) := load_cell yes
    cases Option.some.inj (b.symm.trans f)
  · rintro rfl
    exact (frame check made _).bind (log_hit q r t k)

theorem logged_clients {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      (lib (ι ∘ wire) ;; (stamp x y ;; publish x z)) ;; logRetry x y z) ∧
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      lib (ι ∘ wire) ;; (store (val z) (val .unit) ;;
        ((stamp x y ;; publish x z) ;; logRetry x y z))) :=
  ⟨.seq (issue_client_source src wire).1 logRetry_source,
    .seq (src.reindex wire) (.seq (.store (.port 2) (.lit .unit))
      (.seq issue_source logRetry_source))⟩

end
end CSL.Cmd.Settlement
