import CSL.Cut
import CSL.Receipt
import CSL.Witness
import CSL.Reserve

/-! An admission call whose return value is discarded. The caller
only needs it to be safe, make progress and leave no private heap.
Recovering progress from a ledger test needs address opacity. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {x y : Row Loc}

/-- The converse of Triple.point includes faults and every policy. -/
theorem Triple.at_point (t : Triple (AtRow x) c (AtRow y)) (a : Allocator Loc) (z) :
    c x a z ↔ z = some y := by
  obtain ⟨s,h,u⟩ := t.test a x (fun _ => Iff.rfl)
  cases z with
  | none => simp [h.safe]
  | some v => exact (h.mem _).trans ((u _).trans (Option.some.injEq _ _).symm.to_iff)

/-- A deterministic point step can be cancelled even when the final
assertion tests a whole group. The backwards proof transports the
input family without spreading it over new policies. -/
theorem Triple.bind_point_iff {k : Comp Loc} {Q : Ctx Loc}
    (e : Triple (AtRow x) c (AtRow y)) :
    Triple (AtRow x) (c ;; k) Q ↔ Triple (AtRow y) k Q := by
  refine ⟨fun t => ?_,e.bind⟩
  have h : c x = pure y := by
    funext a z; exact propext (e.at_point a z)
  have back : Triple (AtRow y) (fun _ => pure x) (AtRow x) :=
    Triple.point fun _ _ => Iff.rfl
  apply (back.bind t).congr
  intro r p z hz
  have ez : z = y := (p z).mp hz
  change (pure x >>= (c ;; k)) = k z
  rw [pure_bind,ez]
  change (c x >>= k) = _
  rw [h,pure_bind]

/-- A discarded call can be omitted in the collecting semantics exactly
when this ordinary empty-heap contract holds. Duration is unobserved. -/
theorem Prog.discard_iff (hc : Prog c) (v w : Value Loc) :
    Triple (AtRow (v,Heap.emp)) c (Upper (Atom fun _ => emp)) ↔
      (CSL.constVal v ;; c ;; CSL.constVal w) = CSL.constVal w := by
  rw [seq_assoc]
  constructor
  · intro t
    have forget : Triple (Upper (Atom fun _ => emp)) (CSL.constVal w) (AtRow (w,Heap.emp)) := by
      rw [← upper_atRow]
      apply Triple.rows
      rintro ⟨u,h⟩ m
      change h = Heap.emp at m; subst h
      exact (Triple.const _ _).eachOut rfl
    funext ⟨u,h⟩
    have framed := (t.bind forget).frame_row (.seq hc (.constVal w)) (Heap.emp_disj h)
    simp only [attach,Heap.emp_join] at framed
    change (pure (v,h) >>= (c ;; CSL.constVal w)) = _
    rw [pure_bind]
    funext a z
    exact propext (framed.at_point a z)
  · intro eq
    have t : Triple (AtRow (v,Heap.emp)) (c ;; CSL.constVal w) (AtRow (w,Heap.emp)) := by
      apply Triple.point
      intro a z
      have t := congrFun eq (v,Heap.emp)
      change (pure (v,Heap.emp) >>= (c ;; CSL.constVal w)) = _ at t
      rw [pure_bind] at t
      rw [t]; rfl
    obtain ⟨M,u,j⟩ := t.cut_of_blind (fun _ _ _ => rfl)
    apply u.weaken
    intro s m
    obtain ⟨r,o,h⟩ := j.run (spread_sees s) m
    apply upper_atom.mpr
    intro y l
    have z := (exit_iff o (w,y.2)).mpr ⟨.allFree,y,⟨_,l,rfl⟩,rfl⟩
    exact congrArg Prod.snd ((h _).mp z)

namespace HeapLang

/-- A single continuation test recovers the entire discarded-call
contract. The continuation is exact on the chosen cell. The composite
only needs the upper bound, along with safety and collective progress. -/
theorem discard_before_atom_iff (k : Var → Expr Loc)
    {i v w : Value Loc} {p : Loc} {φ : Value Loc → HProp Loc}
    (fixed : ∀ s : Renaming Loc, s.act i = i)
    (hc : Prog c) (post : Triple (AtRow (v,Heap.cell p w)) c (Atom φ)) :
    Triple (AtRow (i,Heap.cell p w)) (fromInput k ;; constVal v ;; c) (Upper (Atom φ)) ↔
      Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom fun _ => emp)) := by
  let h := Heap.cell p w
  have tail : Prog (constVal v ;; c) := .seq (.constVal v) hc
  rw [seq_assoc]
  constructor
  · intro t
    obtain ⟨s,m,q⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    have bound : BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun _ => emp) := by
      rw [(fromInput_prog k).bound_at]
      intro z bad
      obtain ⟨σ,hit,clear⟩ := lift_at_cell k fixed p w bad
      cases z with
      | none => exact (m.safe (seq_fault.mpr (.inl hit))).elim
      | some y =>
        let f := σ.heap y.2
        have sep : h.disj f := (Heap.emp_disj _).put (clear y rfl) _
        have start : fromInput k (i,h) .allFree
            (some (attach ((σ.onRow y).1,h) f)) := by
          change fromInput k (i,h) .allFree (some ((σ.onRow y).1,f.join h)) at hit
          rw [Heap.join_comm sep.symm] at hit
          exact hit
        have spec := (Triple.const ((σ.onRow y).1,h) v).bind post
        obtain ⟨u,a,b⟩ := spec.test (Allocator.allFree.down f) _ (fun _ => Iff.rfl)
        have sim := tail.simulates .allFree ((σ.onRow y).1,h) f sep a.safe
        obtain ⟨l,o⟩ := u.live
        have run := (sim.1 ((a.mem l).mpr o)).2
        have inside := upper_atom.mp q ((m.mem _).mp (seq_normal.mpr ⟨_,start,run⟩))
        have again := (a.mem _).mpr ((b _).mpr inside)
        have disjoint := (sim.1 again).1
        have empty : f = Heap.emp := by
          apply Heap.ext
          intro j
          show f.get j = none
          exact (disjoint j).elim (fun g => ((Heap.join_none ..).mp g).2) id
        refine ⟨y,rfl,?_⟩
        change y.2 = Heap.emp
        unfold f at empty
        rw [← σ.heap_heap y.2,empty,σ.emp]
    apply bound.triple
    intro X r hx hr
    obtain ⟨a,ha⟩ := origin hx ((hr (i,Heap.emp)).mpr rfl)
    apply Classical.byContradiction
    intro no
    have silent : ∀ z, ¬ fromInput k (i,Heap.emp) a z := by
      intro z e
      obtain ⟨y,eq,_⟩ := bound hr ((hr (i,Heap.emp)).mpr rfl) a _ e
      subst z
      exact no ⟨y,a,step.mpr ⟨_,ha,e⟩⟩
    obtain ⟨b,absent⟩ := silent_with_cell k fixed p w silent
    obtain ⟨y,run⟩ := t.reach.progress (x := (i,h)) b (fun _ => Iff.rfl)
    exact absent _ run
  · intro pre
    have skipCall := ((fromInput_prog k).discard_iff i v).mp pre
    have first := (Triple.const (i,h) v).bind post
    have both : Triple (AtRow (i,h)) (constVal i ;; (fromInput k ;; (constVal v ;; c))) (Atom φ) := by
      rw [← seq_assoc,← seq_assoc,skipCall]
      exact first
    apply (both.weaken (fun r m => ⟨r,Group.incl_refl r,m⟩)).congr
    intro r e z a
    have eq : z = (i,h) := (e z).mp a
    subst z
    change (pure (i,h) >>= (fromInput k ;; (constVal v ;; c))) = _
    rw [pure_bind]

end HeapLang

end
end CSL
