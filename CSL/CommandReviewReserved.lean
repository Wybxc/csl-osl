import CSL.CommandReviewVariants

/-! With a live status slot, the bypass preserves even the behavior
before arbitrary suffixes. The delayed reviewer permits the full
product, including when other inputs give no answer at all. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int}
  {h : Heap Loc} {v : Bool} {s : Group (Heap Loc)}

private theorem reserved_flag
    (m : hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) h) :
    h.get q = some (.bool v) ∧ h.get t = some .unit := by
  obtain ⟨g,f,d,rfl,yes,w⟩ := m
  refine ⟨Heap.join_owned (load_cell yes),?_⟩
  rw [Heap.join_comm d]
  rw [pt_loc] at w
  subst f
  exact Heap.join_owned (Heap.get_cell ..)

private theorem framed_review (q r t : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (reviews x y k)) (review x)
      (Resource (pt z .unit) (Plus (Atom (decision x y k true))
        (Atom (decision x y k false)))) :=
  frame (review_spec _ _ _) (review_source.program (fun _ => q)) _

theorem bypass_reserved (p : Resource (pt (.loc t) .unit)
    (reviews (.loc q) (.loc r) k) s) (i : s.has h) :
    let x := Value.loc q
    let y := Value.loc r
    (review x ;; bypass x y (.loc t)) h = (review x ;; veto x y) h := by
  intro x y
  obtain ⟨_,obs,m⟩ := (framed_review q r t k).run (spread_sees _) p
  funext a z
  apply propext
  simp only [seq,extend_apply,Outcome.bind_mem]
  apply or_congr Iff.rfl
  apply exists_congr
  intro g
  apply and_congr_right
  intro run
  obtain ⟨_,d⟩ := framed_decision m ((exit_iff obs g).mpr ⟨a,h,⟨h,i,rfl⟩,run⟩)
  obtain ⟨bit,live⟩ := reserved_flag d
  rw [bypass,onMatch_live bit live]

/-- The extra declared port can be used safely with any suffix.
The fresh receipt may depend on every earlier allocation choice. -/
theorem bypass_replace (q r t : Loc) (k : Int) (tail : Cmd Loc) (R : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    let P := Resource (pt z .unit) (reviews x y k)
    Triple P ((review x ;; bypass x y z) ;; tail) R ↔
      Triple P ((review x ;; veto x y) ;; tail) R := by
  intro x y z P
  constructor <;> intro u <;> apply u.congr <;> intro s p h i
  · exact congrArg (extend tail) (bypass_reserved p i)
  · exact congrArg (extend tail) (bypass_reserved p i).symm

theorem bypass_common (qt : q ≠ t) (r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (reviews x y k))
      ((review x ;; bypass x y z) ;; (stamp x y ;; publish x z)) (Lower (issued x z)) :=
  (bypass_replace q r t k _ _).mpr (veto_common qt r k)

private theorem veto_reserved
    (m : hsep (decision (.loc q) (.loc r) k true) (pt (.loc t) .unit) h)
    (a : Allocator Loc) (v : Bool) :
    ∃ y, veto (.loc q) (.loc r) h a (some y) ∧
      hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) y := by
  let ι := fun i : Fin 2 => if i = 0 then q else r
  have prog : Program (veto (.loc q) (.loc r)) := veto_source.program ι
  have yes := frame ((veto_yes (.loc q) (.loc r) k).strengthen
    (upper_unique (fun _ _ i j => decision_one i j))) prog (pt (.loc t) .unit)
  rw [resource_upper_atom] at yes
  obtain ⟨_,out,ok⟩ := yes.test a h (upper_atom.mpr (by rintro _ rfl; exact m))
  obtain ⟨y,i,p⟩ := framed_present ok v
  exact ⟨y,(out.mem y).mpr i,p⟩

/-- No negative request can complete while the named slot is live.
The positive request alone generates both decisions. -/
theorem delay_full (qt : q ≠ t) (r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit) (reviews x y k))
      ((review x ;; delay x y z) ;; (stamp x y ;; publish x z)) (issued x z) := by
  intro x y z
  let ι := fun i : Fin 3 => if i = 0 then q else if i = 1 then r else t
  have prog : Program (review x ;; delay x y z) := delay_source.program ι
  apply (issued_iff qt (frame (delay_spec q r t k) prog _)).mpr
  intro s p h i a g run v
  obtain ⟨l,j,o⟩ := seq_normal.mp run
  obtain ⟨_,obs,m⟩ := (framed_review q r t k).run (spread_sees _) p
  obtain ⟨w,d⟩ := framed_decision m ((exit_iff obs l).mpr ⟨a,h,⟨h,i,rfl⟩,j⟩)
  obtain ⟨bit,live⟩ := reserved_flag d
  have test : load (val x) l = some (.bool w) := bit
  rw [delay,branch,test] at o
  cases w
  · change onMatch x z Cmd.skip diverge l a _ at o
    rw [onMatch_live bit live] at o
    contradiction
  obtain ⟨u,ok,d'⟩ := veto_reserved d a v
  refine ⟨u,seq_normal.mpr ⟨l,j,?_⟩,d'⟩
  rw [delay,branch,test]
  exact ok

end
end CSL.Cmd.Settlement
