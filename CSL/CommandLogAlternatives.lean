import CSL.CommandLogProjection
import CSL.CommandSlotContents

/-! With the same offers at issuance and retry, a failed retry
requires both success and a run with no attempt. An earlier, weaker
contract only required success. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc}
  {s : Group (Heap Loc)} {x : Value Loc}

/-- Either no retry fails, or all three states occur. The second
atom is exact. Neither the first nor the second permits an empty group. -/
def retryOutcomes (x : Value Loc) : HCtx Loc :=
  let ok := fun h => pt x .unit h ∨ pt x (.bool true) h
  fun s => Upper (Atom ok) s ∨ Atom (fun h => ok h ∨ pt x (.bool false) h) s

theorem retryOutcomes_iff :
    retryOutcomes x s ↔ recorded x s ∧
      (Lower (Upper (Atom (pt x (.bool false)))) s → Lower (Upper (Atom (pt x .unit))) s) := by
  let ok := fun h => pt x .unit h ∨ pt x (.bool true) h
  have distinct {v w : Value Loc} {h : Heap Loc} (u : pt x v h) (t : pt x w h) : v = w := by
    exact Option.some.inj ((load_one u).symm.trans (load_one t))
  constructor
  · intro p
    have inside {h} (i : s.has h) : ok h ∨ pt x (.bool false) h := by
      rcases p with safe|full
      · exact .inl (upper_atom.mp safe i)
      · exact (full h).mp i
    have all {h} (i : s.has h) (bad : pt x (.bool false) h) :
        Atom (fun g => ok g ∨ pt x (.bool false) g) s := by
      rcases p with safe|full
      · rcases upper_atom.mp safe i with u|u <;> cases distinct bad u
      exact full
    refine ⟨⟨upper_atom.mpr ?_,?_⟩,?_⟩
    · intro g i
      rcases inside i with (v|v)|v
      · exact .inl v
      · exact .inr ⟨true,v⟩
      · exact .inr ⟨false,v⟩
    · intro u slice
      obtain ⟨h,i⟩ := u.live
      obtain ⟨j,b,w⟩ := (slice h).mp i
      cases b
      · obtain ⟨p,hx⟩ := pt_address w
        have one : pt x (.bool true) (Heap.cell p (.bool true)) := ⟨p,hx,rfl⟩
        exact lower_upper_atom.mpr ⟨_,(slice _).mpr
          ⟨(all j w _).mpr (.inl (.inr one)),true,one⟩,one⟩
      · exact lower_upper_atom.mpr ⟨_,i,w⟩
    · intro hit
      obtain ⟨h,i,w⟩ := lower_upper_atom.mp hit
      obtain ⟨p,hx⟩ := pt_address w
      have one : pt x .unit (Heap.cell p .unit) := ⟨p,hx,rfl⟩
      exact lower_upper_atom.mpr ⟨_,(all i w _).mpr (.inl (.inl one)),one⟩
  · rintro ⟨p,extra⟩
    have cover {h} (i : s.has h) : ok h ∨ pt x (.bool false) h := by
      rcases upper_atom.mp p.1 i with u|⟨_|_,v⟩
      · exact .inl (.inl u)
      · exact .inr v
      · exact .inl (.inr v)
    by_cases failed : ∃ h, s.has h ∧ pt x (.bool false) h
    · right
      obtain ⟨f,j,w⟩ := failed
      obtain ⟨u,k,z⟩ := lower_upper_atom.mp (extra (lower_upper_atom.mpr ⟨f,j,w⟩))
      obtain ⟨g,l,_,y⟩ := lower_upper_atom.mp
        (cond_hit_iff.mp p.2 (lower_upper_atom.mpr ⟨f,j,false,w⟩))
      intro h
      refine ⟨cover,?_⟩
      rintro ((m|m)|m)
      · exact pt_unique _ _ z m ▸ k
      · exact pt_unique _ _ y m ▸ l
      · exact pt_unique _ _ w m ▸ j
    · exact .inl (upper_atom.mpr fun h i =>
        (cover i).resolve_right fun v => failed ⟨h,i,v⟩)

theorem merge_retry (x : Value Loc) : Fusion (retryOutcomes x) ⊢ᶜ retryOutcomes x := by
  rintro _ ⟨J,inst,u,rfl,t⟩
  letI : Nonempty J := inst
  apply retryOutcomes_iff.mpr
  refine ⟨recorded_fusion x ⟨J,inst,u,rfl,fun i => (retryOutcomes_iff.mp (t i)).1⟩,?_⟩
  intro failure
  obtain ⟨h,⟨j,i⟩,w⟩ := lower_upper_atom.mp failure
  obtain ⟨g,k,v⟩ := lower_upper_atom.mp
    ((retryOutcomes_iff.mp (t j)).2 (lower_upper_atom.mpr ⟨h,i,w⟩))
  exact lower_upper_atom.mpr ⟨_,⟨j,k⟩,v⟩


/-- Witnesses for both alternatives use the very same policy and
initial heap as the failure. In particular the second witness is a
genuine non-attempt, not the first attempt reclassified as success. -/
theorem retry_siblings {h g : Heap Loc}
    (entry : hsep (releasable (.loc q) (.loc r)) (pt (.loc t) .unit) h)
    (a : Allocator Loc)
    (failed : g.get q = some (.bool false)) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let code := (stamp x y ;; publish x z) ;; logRetry x y z
    let out := fun w => some ((Heap.cell q w).join (Heap.cell t .unit))
    code h a (some g) → code h a (out (.bool true)) ∧ code h a (out .unit) := by
  intro x y z code out run
  obtain ⟨b,l,j,k,eq⟩ := (log_decision_eval entry a _).mp run
  rw [Option.some.inj eq,Heap.join_owned (Heap.get_cell ..)] at failed
  have br : b = r := by
    by_cases e : b = r
    · exact e
    rw [ite_eq_right e] at failed
    cases failed
  subst b
  have ne : j ≠ r := by
    intro e
    simp [e] at failed
  exact ⟨(log_decision_eval entry a _).mpr ⟨r,l,r,l,by simp [out]⟩,
    (log_decision_eval entry a _).mpr ⟨j,k,j,k,by simp [out,ne]⟩⟩

theorem log_outcomes (q r t : Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (Upper (Atom (releasable x y))))
      ((stamp x y ;; publish x z) ;; logRetry x y z)
      (Resource (pt z .unit) (retryOutcomes x)) := by
  intro x y z
  rintro X ⟨s,obs,m⟩
  obtain ⟨v,out,p⟩ := (log_decisions q r t).run obs m
  rw [← recorded_with] at p
  obtain ⟨u,record,cover,give⟩ := p
  refine ⟨v,out,u,retryOutcomes_iff.mpr ⟨record,?_⟩,cover,give⟩
  intro hit
  obtain ⟨g,i,bad⟩ := lower_upper_atom.mp hit
  obtain ⟨f,_,_,j⟩ := give g i
  obtain ⟨a,h,origin,run⟩ := (exit_iff out _).mp j
  rw [resource_upper_atom] at m
  have first := upper_atom.mp m (seen obs origin)
  have flag : (g.join f).get q = some (.bool false) :=
    Heap.join_owned (show g.get q = some (.bool false) from load_one bad)
  have alt := (retry_siblings first a flag run).2
  obtain ⟨l,w,_,eq,k,_⟩ := cover _ ((exit_iff out _).mpr ⟨a,h,origin,alt⟩)
  have hq : l.get q = some .unit := by
    have bit : ∃ w, pt x w l := by
      rcases upper_atom.mp record.1 k with a|⟨b,a⟩
      · exact ⟨_,a⟩
      · exact ⟨_,a⟩
    obtain ⟨b,take⟩ := bit
    have read : l.get q = some b := load_one take
    have ueq := Heap.join_owned (f := w) read
    rw [← eq,Heap.join_owned (Heap.get_cell ..)] at ueq
    exact read.trans ueq.symm
  refine lower_upper_atom.mpr ⟨l,k,?_⟩
  rcases upper_atom.mp record.1 k with a|⟨b,a⟩
  · exact a
  · cases Option.some.inj (hq.symm.trans (show l.get q = some (.bool b) from load_one a))


/-- The same argument is valid for any postcondition on the other
cells that is preserved by merging contributions from different
destinations. Each case can use a different temporary. -/
theorem log_via_slot (d : Loc) {B : HCtx Loc}
    (merge : Fusion B ⊢ᶜ B)
    (direct : ∀ t : Loc,
      let x := Value.loc q
      let y := Value.loc r
      let z := Value.loc t
      Triple (Resource (pt z .unit) (Upper (Atom (releasable x y))))
        ((stamp x y ;; publish x z) ;; logRetry x y z) (Resource (pt z .unit) B)) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Resource (statusSlot d) (Upper (Atom (releasable x y))))
      (logTo x y (load (val (.loc d)))) (Resource (statusSlot d) B) := by
  intro x y
  let D := fun t => pt (.loc d) (.loc t)
  let T := fun (t : Loc) g => ∃ w, pt (.loc t) w g
  let A := Upper (Atom (releasable x y))
  let R := fun t => Resource (D t) (Resource (T t) A)
  let run := logTo x y (load (val (.loc d)))
  have check (t) : Triple (R t) run (Resource (statusSlot d) B) := by
    have test : Triple (Resource (T t) A) (logTo x y (val (.loc t)))
        (Resource (pt (.loc t) .unit) B) :=
      (initialize_iff t .unit).mpr (direct t)
    have prog := (logTo_source (Loc := Loc) (n := 3) 0 1 (.port 2)).program
      (fun i => if i = 0 then q else if i = 1 then r else t)
    have same := (frame_rewrite (F := D t) (d := run) prog test (by
      intro f w
      unfold D at w
      rw [pt_loc] at w
      subst f
      exact logTo_agrees q r d t)).1
    rw [resource_comp _ _ B] at same
    apply same.weaken
    apply resource_left
    rintro _ ⟨u,v,cut,e,p,k⟩
    exact ⟨t,u,v,cut,e,p,.unit,k⟩
  apply (Triple.alt check).fusion.consequence
  · rw [resource_upper_atom]
    intro s p
    let J := {h // s.has h}
    haveI : Nonempty J := by obtain ⟨h,i⟩ := s.live; exact ⟨h,i⟩
    refine ⟨J,inferInstance,fun j => Group.one j.val,Group.ext ?_,?_⟩
    · intro h
      exact ⟨fun i => ⟨⟨h,i⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.property⟩
    · intro j
      obtain ⟨u,f,cut,eq,m,t,own⟩ := upper_atom.mp p j.property
      refine ⟨t,?_⟩
      unfold R A
      rw [resource_comp,resource_upper_atom]
      exact upper_atom.mpr (by rintro _ rfl; exact ⟨_,_,cut,eq,m,own⟩)
  · rw [← resource_fusion]
    exact resource_mono merge

end
end CSL.Cmd.Settlement
