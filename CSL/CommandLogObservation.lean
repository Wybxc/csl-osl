import CSL.CommandManagedCases

/-! What information about the reviewer can the returned log expose?
Compare the complete outcomes before hiding any policy. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {F G : HProp Loc} {c k l : Cmd Loc}
  {h : Heap Loc}

/-- The suffix can depend on the policy. It suffices that, at that
same policy, it treats all admissible exits alike. Upper inputs
give a nonempty exit for each admitted single heap and policy. -/
theorem same_after (left : Triple (Upper (Atom F)) c (Upper (Atom G)))
    (right : Triple (Upper (Atom F)) k (Upper (Atom G)))
    (forget : ∀ g, G g → ∀ j, G j → ∀ a, l g a = l j a) (m : F h) :
    (c ;; l) h = (k ;; l) h := by
  funext a z
  have test : Upper (Atom F) (Group.one h) := upper_atom.mpr (by rintro _ rfl; exact m)
  obtain ⟨s,o,b⟩ := left.test a _ test
  obtain ⟨t,u,w⟩ := right.test a _ test
  obtain ⟨x,i⟩ := s.live
  obtain ⟨y,j⟩ := t.live
  apply propext
  simp only [seq,extend_apply,Outcome.bind_mem,o.safe,u.safe,and_false,false_or]
  constructor
  · rintro ⟨g,v,p⟩
    exact ⟨y,(u.mem y).mpr j,by
      rwa [← forget g (upper_atom.mp b ((o.mem g).mp v)) y (upper_atom.mp w j) a]⟩
  · rintro ⟨g,v,p⟩
    exact ⟨x,(o.mem x).mpr i,by
      rwa [← forget g (upper_atom.mp w ((u.mem g).mp v)) x (upper_atom.mp b i) a]⟩

/-- Pointwise equality of suffixes is only needed on reachable
intermediates. The original occurrence keeps its policy. -/
theorem same_suffix {P : HCtx Loc} {s : Group (Heap Loc)}
    (call : Triple P c (Upper (Atom G))) (same : ∀ g, G g → k g = l g)
    (m : P s) (i : s.has h) : (c ;; k) h = (c ;; l) h := by
  obtain ⟨_,o,b⟩ := call.run (spread_sees _) m
  funext a z
  apply propext
  simp only [seq,extend_apply,Outcome.bind_mem]
  apply or_congr Iff.rfl
  exact exists_congr fun g => and_congr_right fun j => by
    rw [same g (upper_atom.mp b ((exit_iff o g).mpr ⟨a,h,⟨h,i,rfl⟩,j⟩))]

namespace Settlement
open Classical
variable {q r t d : Loc}

private theorem direct_run (m : hsep (releasable (.loc q) (.loc r))
      (pt (.loc t) .unit) h) (a : Allocator Loc) (o) :
    let T := Heap.cell t (.unit : Value Loc)
    let base := (Heap.cell q .unit).join T
    logTo (.loc q) (.loc r) (val (.loc t)) h a o ↔
      ∃ b, a.offers base b ∧ ∃ j, a.offers base j ∧
        o = some ((Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)).join T) := by
  intro T base
  let x := Value.loc q
  let y := Value.loc r
  let z := Value.loc t
  have valid : h.get t = some .unit := by rw [hsep_comm] at m; exact load_cell m
  have reset u : store (val z) (val .unit) h a u ↔ u = some h := by
    simp [store,z,slot_val t valid,val,Heap.put_same valid]
  change (store (val z) (val .unit) ;; ((stamp x y ;; publish x z) ;; logRetry x y z)) h a o ↔ _
  rw [seq_single _ reset]
  exact log_decision_eval m a o

/-- Reading the fixed root introduces no second source of offers.
The two witnesses cover all ways of issuing and retrying. -/
theorem log_installed_eval
    (left : hsep (hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit))
      (pt (.loc d) (.loc t)) h) (a : Allocator Loc) (o) :
    let x := Value.loc q
    let y := Value.loc r
    let finish := logTo x y (load (val (.loc d)))
    let T := Heap.cell t (.unit : Value Loc)
    let D := Heap.cell d (.loc t)
    let base := (Heap.cell q .unit).join T
    finish h a o ↔ ∃ b, (a.down D).offers base b ∧ ∃ j, (a.down D).offers base j ∧
      o = some (((Heap.cell q (if b = r then .bool (decide (j = r)) else .unit)).join T).join D) := by
  intro x y finish T D base
  let slot := pt (.loc t) .unit
  let f := Heap.cell d (.loc t)
  let direct := logTo x y (val (.loc t))
  have made : Program direct := (logTo_source (Loc := Loc) (n := 3) 0 1 (.port 2)).program
    (fun i => if i = 0 then q else if i = 1 then r else t)
  have compare (a : Allocator Loc) {u} (v : hsep (releasable x y) slot u) (cut : u.disj f) (z) :
      finish (u.join f) a z ↔ ∃ l, direct u (a.down f) (some l) ∧ z = some (l.join f) := by
    have safe : ¬ direct u (a.down f) none := by
      intro bad
      obtain ⟨_,_,_,_,e⟩ := (direct_run v _ none).mp bad
      contradiction
    rw [show finish (u.join f) a = direct (u.join f) a from logTo_agrees q r d t u a cut safe]
    exact (made.simulates a _ f cut safe).2 z
  obtain ⟨u,v,sep,rfl,l,e⟩ := left
  rw [pt_loc] at e
  subst v
  rw [compare a l sep]
  constructor
  · rintro ⟨g,m,rfl⟩
    obtain ⟨b,w,j,n,r⟩ := (direct_run l _ _).mp m
    exact ⟨b,w,j,n,by rw [Option.some.inj r]⟩
  · rintro ⟨b,w,j,n,rfl⟩
    exact ⟨_,(direct_run l _ _).mpr ⟨b,w,j,n,rfl⟩,rfl⟩

/-- The log inspects offers on just one heap. A second policy may
differ everywhere else, even on other admissible input heaps. -/
theorem log_same_offers (q r d t : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let slot := pt (.loc t) .unit
    let shape := hsep (hsep (releasable x y) slot) (pt (.loc d) (.loc t))
    let finish := logTo x y (load (val (.loc d)))
    let D := Heap.cell d (.loc t)
    let base := (Heap.cell q (.unit : Value Loc)).join (Heap.cell t .unit)
    ∀ g, shape g → ∀ j, shape j → ∀ a b : Allocator Loc,
      (a.down D).offers base = (b.down D).offers base → finish g a = finish j b := by
  intro x y slot shape finish D base g left j right a a2 offers
  funext z
  apply propext
  refine (log_installed_eval left a z).trans (Iff.trans ?_ (log_installed_eval right a2 z).symm)
  dsimp [base,D] at offers
  simp only [offers]

/-- No decision information, including the ledger payload, remains
after this suffix. The destination and the policy are held fixed. -/
theorem log_forgets (q r d t : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let slot := pt (.loc t) .unit
    let shape := hsep (hsep (releasable x y) slot) (pt (.loc d) (.loc t))
    let finish := logTo x y (load (val (.loc d)))
    ∀ g, shape g → ∀ j, shape j → ∀ a, finish g a = finish j a := by
  intro _ _ _ _ _ g l j v a
  exact log_same_offers q r d t g l j v a a rfl

/-- The final log cannot distinguish any two reviewers satisfying
the per-input layout contract. The equality includes all outcomes,
separately at each policy, before any further command is run. -/
theorem managed_forgets (pc : Program c) (pk : Program k)
    (left : Triple (Upper (Atom F)) c (Upper (Atom (releasable (.loc q) (.loc r)))))
    (right : Triple (Upper (Atom F)) k (Upper (Atom (releasable (.loc q) (.loc r)))))
    {old : Value Loc} (entry : hsep F (pt (.loc d) old) h) :
    managedLog (.loc q) (.loc r) (.loc d) c h =
      managedLog (.loc q) (.loc r) (.loc d) k h := by
  let x := Value.loc q
  let y := Value.loc r
  let z := Value.loc d
  have start := allocate_frame z old .unit (Upper (Atom F)) (.val _) (fun _ _ => rfl)
  rw [resource_upper_atom,resource_upper_atom] at start
  unfold managedLog
  have initial : Upper (Atom (hsep F (pt z old))) (Group.one h) :=
    upper_atom.mpr (by rintro _ rfl; exact entry)
  apply same_suffix start _ initial (show (Group.one h).has h from rfl)
  rintro g ⟨j,f,cut,rfl,m,t,parts⟩
  let T := pt (.loc t) .unit
  let D := pt z (.loc t)
  have ready : hsep (hsep F T) D (j.join f) := by
    rw [hsep_assoc,hsep_comm T]
    exact ⟨_,_,cut,rfl,m,parts⟩
  have add {e : Cmd Loc} (made : Program e)
      (tr : Triple (Upper (Atom F)) e (Upper (Atom (releasable x y)))) :
      Triple (Upper (Atom (hsep (hsep F T) D))) e
        (Upper (Atom (hsep (hsep (releasable x y) T) D))) := by
    have result := frame (frame tr made T) made D
    simp only [resource_upper_atom] at result
    exact result
  have same := same_after (add pc left) (add pk right) (log_forgets q r d t) ready
  exact congrArg (extend [cmd| free(*z) ;; *z := #()]) same

end Settlement
end
end CSL.Cmd
