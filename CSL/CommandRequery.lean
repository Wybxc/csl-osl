import CSL.CommandRelease

/-! A public cut can already fail for commands. Only pointer equality,
release and restoring the original heap are needed. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- If the first probe got the reference address, restore the starting
heap and try it again. Otherwise accept immediately. -/
def recheck (p b : Value Loc) (c : Cmd Loc) : Cmd Loc := [cmd|
  if: *p == b then (*p := #() ;; {c} ;; *p := (*p == b))
  else *p := #true]

theorem recheck_program (p b : Value Loc) {c : Cmd Loc} (hc : Program c) :
    Program (recheck p b c) :=
  .branch (.equal (.load (.val _)) (.val _))
    (.seq (.store (.val _) (.val _))
      (.seq hc (.store (.val _) (.equal (.load (.val _)) (.val _)))))
    (.store (.val _) (.val _))

theorem probe_then (p : Loc) (w : Value Loc) (k : Cmd Loc) (a : Allocator Loc) (z) :
    (probe (.loc p) ;; k) (Heap.cell p w) a z ↔
      ∃ d, a.offers (Heap.cell p w) d ∧ k (Heap.cell p (.loc d)) a z := by
  rw [seq,extend_apply,Outcome.bind_mem]
  simp only [probe_cell]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨d,u,t⟩,v⟩)
    · contradiction
    · cases Option.some.inj t
      exact ⟨d,u,v⟩
  · rintro ⟨d,u,t⟩
    exact .inr ⟨_,⟨d,u,rfl⟩,t⟩

private theorem put_cell (p : Loc) (w v : Value Loc) (a : Allocator Loc) (z) :
    store (val (.loc p)) (val v) (Heap.cell p w) a z ↔ z = some (Heap.cell p v) := by
  simp only [store,slot_val p (Heap.get_cell p w),val]
  simp [Heap.cell]

private theorem check_cell (p : Loc) (v b : Value Loc) (a : Allocator Loc) (z) :
    store (val (.loc p)) (equal (load (val (.loc p))) (val b)) (Heap.cell p v) a z ↔
      z = some (Heap.cell p (.bool (decide (v = b)))) := by
  have rhs : equal (load (val (.loc p))) (val b) (Heap.cell p v) =
      some (.bool (decide (v = b))) := by simp [equal,load,val]
  simp only [store,rhs,slot_val p (Heap.get_cell p v)]
  simp [Heap.cell]

private theorem recheck_eq (p : Loc) (b : Value Loc) (c : Cmd Loc) (a : Allocator Loc) (z) :
    recheck (.loc p) b c (Heap.cell p b) a z ↔
      (c ;; store (val (.loc p)) (equal (load (val (.loc p))) (val b)))
        (Heap.cell p .unit) a z := by
  have test : equal (load (val (.loc p))) (val b) (Heap.cell p b) =
      some (.bool true) := by simp [equal,load,val]
  rw [recheck,branch,test]
  exact seq_single _ (put_cell p b .unit a) _

private theorem recheck_ne {v b : Value Loc} (ne : v ≠ b) (p : Loc)
    (c : Cmd Loc) (a : Allocator Loc) (z) :
    recheck (.loc p) b c (Heap.cell p v) a z ↔ z = some (Heap.cell p (.bool true)) := by
  have test : equal (load (val (.loc p))) (val b) (Heap.cell p v) =
      some (.bool false) := by simp [equal,load,val,ne]
  rw [recheck,branch,test]
  exact put_cell _ _ _ _ _

/-- Both occurrences may be replaced together by any implementation with
this ordinary slot contract. No determinism or allocation restriction. -/
theorem recheck_contract (x b : Value Loc) {c : Cmd Loc}
    (spec : Triple (Atom (pt x .unit)) c (Upper (Atom (fun h => ∃ v, pt x v h)))) :
    Triple (Atom (pt x .unit)) (c ;; recheck x b c) (Lower (Atom (pt x (.bool true)))) := by
  rintro X ⟨r,m,k⟩
  obtain ⟨s,i⟩ := r.live
  obtain ⟨p,rfl⟩ := pt_address ((k s).mp i)
  rw [pt_loc,atom_one] at k
  subst r
  let h := Heap.cell p .unit
  let y := Heap.cell p (.bool true)
  let full := c ;; recheck (.loc p) b c
  have pre : Atom (pt (.loc p) .unit) (Group.one h) := by rw [pt_loc,atom_one]
  have point (a : Allocator Loc) : ¬ c h a none ∧
      ∀ g, c h a (some g) → ∃ v, g = Heap.cell p v := by
    obtain ⟨u,t,w⟩ := spec.test a h pre
    refine ⟨t.safe,fun g l => ?_⟩
    obtain ⟨v,q⟩ := upper_atom.mp w ((t.mem g).mp l)
    exact ⟨v,by simpa using q⟩
  have safe (a : Allocator Loc) : ¬ full h a none := by
    obtain ⟨ok,shape⟩ := point a
    rw [show full = (c ;; recheck (.loc p) b c) from rfl,seq_fault]
    rintro (u|⟨g,t,run⟩)
    · exact ok u
    obtain ⟨v,rfl⟩ := shape g t
    by_cases e : v = b
    · subst v
      rw [recheck_eq,seq_fault] at run
      rcases run with bad|⟨g,u,t⟩
      · exact ok bad
      obtain ⟨w,rfl⟩ := shape g u
      cases (check_cell _ _ _ _ _).mp t
    · cases (recheck_ne e p c a _).mp run
  have hit (a : Allocator Loc) : full h a (some y) := by
    obtain ⟨g,t⟩ := spec.progress a pre
    obtain ⟨v,rfl⟩ := (point a).2 g t
    refine seq_normal.mpr ⟨_,t,?_⟩
    by_cases e : v = b
    · subst v
      exact (recheck_eq _ _ _ _ _).mpr (seq_normal.mpr
        ⟨_,t,(check_cell _ _ _ _ _).mpr (by simp [y])⟩)
    · exact (recheck_ne e p c a _).mpr rfl
  obtain ⟨a,t⟩ := origin m (x := h) rfl
  let out (g : Heap Loc) := ∃ α u, X α (some u) ∧ full u α (some g)
  have live : out y := ⟨a,h,t,hit a⟩
  refine ⟨⟨out,y,live⟩,sees_extend m ?_ (fun _ => Iff.rfl),Group.one y,?_,?_⟩
  · intro α u l
    have e : u = h := seen m l
    exact e.symm ▸ safe α
  · rintro _ rfl
    exact live
  · rw [pt_loc,atom_one]

theorem recheck_hit (p b : Value Loc) :
    Triple (Atom (pt p .unit)) (probe p ;; recheck p b (probe p))
      (Lower (Atom (pt p (.bool true)))) :=
  recheck_contract _ _ (probe_slot p .unit)

/-- Only the successful result has to coexist with every background. -/
theorem recheck_common (x b : Value Loc) {c : Cmd Loc} (hc : Program c)
    (spec : Triple (Atom (pt x .unit)) c (Upper (Atom (fun h => ∃ v, pt x v h))))
    (R : HCtx Loc) :
    Triple (Sep (Atom (pt x .unit)) R) (c ;; recheck x b c)
      (Lower (Sep (Atom (pt x (.bool true))) R)) :=
  common_atom (recheck_contract x b spec) (.seq hc (recheck_program _ _ hc)) R

private theorem another (p b : Loc) : ∃ d, p ≠ d ∧ d ≠ b := by
  obtain ⟨d,h⟩ := InfiniteLoc.fresh [p,b]
  simp at h
  exact ⟨d,Ne.symm h.1,h.2⟩

/-- Failure ranges over all predicates of nonempty heap groups. No
restriction on the syntax or size of the candidate cut is used. -/
theorem recheck_no_cut {p b : Loc} (pb : p ≠ b) :
    let x := Value.loc p
    ¬ ∃ Q : HCtx Loc, Triple (Atom (pt x .unit)) (probe x) Q ∧
      Triple Q (recheck x (.loc b) (probe x)) (Lower (Atom (pt x (.bool true)))) := by
  obtain ⟨d,pd,db⟩ := another p b
  rintro x ⟨Q,s,t⟩
  have q := s.force (prefer (fun _ => b)) (by rw [pt_loc,atom_one]) (probe_prefer pb .unit)
  have bad (z) : recheck x (.loc b) (probe x) (Heap.cell p (.loc b)) (prefer (fun _ => d)) z ↔
      z = some (Heap.cell p (.bool false)) := by
    rw [recheck_eq,seq_single _ (probe_prefer pd .unit),check_cell]
    simp [db]
  obtain ⟨u,l,g⟩ := t.force _ q bad
  rw [show x = .loc p from rfl,pt_loc,atom_one] at g
  subst u
  have e : Heap.cell p (.bool true) = Heap.cell p (.bool false) :=
    l (x := Heap.cell p (.bool true)) rfl
  simpa using congrArg (fun h => h.get p) e

/-- With two different implementations the very same two ordinary
contracts do not suffice. This failure needs no allocation. -/
theorem recheck_mixed (p : Loc) {b d : Value Loc} (db : d ≠ b) :
    let x := Value.loc p
    let spec := fun c : Cmd Loc =>
      Triple (Atom (pt x .unit)) c (Upper (Atom (fun h => ∃ v, pt x v h)))
    spec [cmd| *x := b] ∧ spec [cmd| *x := d] ∧
    ¬ Triple (Atom (pt x .unit)) ([cmd| *x := b] ;; recheck x b [cmd| *x := d])
      (Lower (Atom (pt x (.bool true)))) := by
  intro x spec
  have ok (v : Value Loc) : spec [cmd| *x := v] := by
    have s := assign emp x .unit v (e := val v) (by intros; rfl)
    rw [hsep_emp,hsep_emp] at s
    exact s.weaken (fun _ m => upper_atom.mpr (fun h t => ⟨v,(m h).mp t⟩))
  refine ⟨ok b,ok d,?_⟩
  intro t
  have bad (z) : ([cmd| *x := b] ;; recheck x b [cmd| *x := d])
      (Heap.cell p .unit) .allFree z ↔ z = some (Heap.cell p (.bool false)) := by
    rw [seq_single _ (put_cell p .unit b .allFree),recheck_eq,
      seq_single _ (put_cell p .unit d .allFree),check_cell]
    simp [db]
  obtain ⟨u,l,g⟩ := t.force .allFree (by rw [pt_loc,atom_one]) bad
  rw [show x = .loc p from rfl,pt_loc,atom_one] at g
  subst u
  have e : Heap.cell p (.bool true) = Heap.cell p (.bool false) :=
    l (x := Heap.cell p (.bool true)) rfl
  simpa using congrArg (fun h => h.get p) e

/-- A false comparison requires that b was offered on the first call. -/
private theorem flag_shape {p b : Loc} {a : Allocator Loc} {g : Heap Loc}
    (run : (probe (.loc p) ;; recheck (.loc p) (.loc b) (probe (.loc p)))
      (Heap.cell p .unit) a (some g)) :
    ∃ i : Bool, g = Heap.cell p (.bool i) ∧
      (i = false → a.offers (Heap.cell p .unit) b) := by
  obtain ⟨v,t,r⟩ := (probe_then _ _ _ _ _).mp run
  by_cases e : v = b
  · subst v
    rw [recheck_eq,probe_then] at r
    obtain ⟨w,_,l⟩ := r
    exact ⟨_,Option.some.inj ((check_cell _ _ _ _ _).mp l),fun _ => t⟩
  · exact ⟨true,Option.some.inj ((recheck_ne (by simpa using e) _ _ _ _).mp r),by simp⟩

/-- The same program has a common true result, yet no complete product
with this fixed group. The empty background allows a false result.
The occupied one prevents even the first offer of b. -/
theorem recheck_not_independent {p b : Loc} (pb : p ≠ b)
    (Q : HCtx Loc) :
    let x := Value.loc p
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell b (.bool true)))
    ¬ Triple (Sep (Atom (pt x .unit)) (· = T)) (probe x ;; recheck x (.loc b) (probe x))
      (Sep Q (· = T)) := by
  obtain ⟨d,pd,db⟩ := another p b
  intro x T t
  let h := Heap.cell p .unit
  let f := Heap.cell b (.bool true)
  let y := Heap.cell p (.bool false)
  let c := probe x ;; recheck x (.loc b) (probe x)
  have disj (g) (m : T.has g) : h.disj g := by
    rcases m with rfl|rfl
    · exact Heap.disj_emp _
    · exact cell_disjoint pb _ _
  have input := sep_cell_image p .unit T disj
  have miss : c h .allFree (some y) := by
    have ab : Allocator.allFree.offers h b := Heap.get_other _ _ pb.symm
    have ad : Allocator.allFree.offers h d := Heap.get_other _ _ pd.symm
    refine (probe_then _ _ _ _ _).mpr ⟨b,ab,(recheck_eq _ _ _ _ _).mpr ?_⟩
    exact (probe_then _ _ _ _ _).mpr ⟨d,ad,(check_cell _ _ _ _ _).mpr (by simp [db,y])⟩
  obtain ⟨s,e,u,v,_,rfl,cross,full⟩ := t.run (fixed_sees .allFree _) input
  have got : s.has y := (fixed_exit e _).mpr
    ⟨h,⟨Heap.emp,.inl rfl,(Heap.join_emp _).symm⟩,miss⟩
  have absent : y.get b = none := Heap.get_other _ _ pb.symm
  have localMiss : u.has y := by
    obtain ⟨g,l,_,w,m,n⟩ := (full y).mp got
    rcases n with rfl|rfl
    · simpa [w] using m
    · rw [w,Heap.join_none] at absent
      simp at absent
  have other := (full (y.join f)).mpr
    ⟨y,f,cross y localMiss _ (.inr rfl),rfl,localMiss,.inr rfl⟩
  obtain ⟨_,⟨g,m,rfl⟩,hit⟩ := (fixed_exit e _).mp other
  have prog : Program c := .seq (probe_program x) (recheck_program _ _ (probe_program x))
  have safe : ¬ c h (Allocator.allFree.down g) none := by
    obtain ⟨_,q,_⟩ := (recheck_hit x (.loc b)).test (Allocator.allFree.down g) h
      (by rw [pt_loc,atom_one])
    exact q.safe
  obtain ⟨l,z,j⟩ := ((prog.simulates .allFree h g (disj g m) safe).2 _).mp hit
  obtain ⟨i,rfl,need⟩ := flag_shape z
  have eq := Option.some.inj j
  have iFalse : i = false := by
    have w := congrArg (fun k => k.get p) eq
    simpa [y,Heap.join] using w.symm
  have offered := need iFalse
  rw [Allocator.down_offers _ (disj g m)] at offered
  have clear : (h.join g).get b = none := offered
  rcases m with rfl|rfl
  · rw [Heap.join_emp] at eq
    have wrong : (y.join f).get b = none := eq.symm ▸
      (show (Heap.cell p (.bool i)).get b = none from Heap.get_other _ _ pb.symm)
    simp [f] at wrong
  · simp at clear

end
end CSL.Cmd
