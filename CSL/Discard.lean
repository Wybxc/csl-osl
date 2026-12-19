import CSL.Vacancy

/-! Splitting a discarded call without assuming a continuation contract.
The watched address must be free before the first call and on every
normal return of the composite. No syntactic absence of allocation or
observation of the allocator is needed. -/
namespace CSL
noncomputable section

/-- One common result group contains all exits of one input that is
productive under every policy. In particular an existential witness
chosen by the postcondition can be kept outside the row assertion. -/
theorem Triple.row_in_result {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc}
    {c : Comp Loc} {r : Cap Loc} (t : Triple P c Q) (hr : P r) :
    ∃ s, Q s ∧ ∃ x, r.has x ∧ Triple (AtRow x) c (Upper (Atom (Function.curry s.has))) := by
  obtain ⟨s,h,q⟩ := t.run (spread_sees r) hr
  have hit : Q ⊢ᶜ Lower (Upper (Atom fun _ _ => True)) := by
    intro g _
    obtain ⟨y,m⟩ := g.live
    exact lower_upper_atom.mpr ⟨y,m,trivial⟩
  obtain ⟨x,m,runs⟩ := t.forces hit hr
  have bound (a : Allocator Loc) (y : Row Loc) (out : c x a (some y)) : s.has y :=
    (exit_iff h y).mpr ⟨a,x,⟨x,m,rfl⟩,out⟩
  refine ⟨s,q,x,m,triple_upper_atom_iff.mpr ⟨?_,?_⟩⟩
  · intro g one w hw a z run
    have eq : w = x := (one w).mp hw
    subst w
    cases z with
    | none => exact (step_safe h (a := a) ⟨x,m,rfl⟩ run).elim
    | some y => exact ⟨y,rfl,bound a _ run⟩
  · intro g one
    refine ⟨x,(one _).mpr rfl,fun a => ?_⟩
    obtain ⟨y,u,_⟩ := runs a
    exact ⟨y,u,bound a y u⟩

namespace HeapLang
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {i v : Value Loc}
  {p : Loc} {h : Heap Loc}

/-- A two-sided Bind rule for a discarded result. The tail may use the
original argument, touch the heap, or depend on the allocation policy.
Neither component needs an a priori contract. -/
theorem split_discard_at (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    {Q : Ctx Loc} (hc : Prog c) (free : h.get p = none)
    (vacant : Q ⊢ᶜ Upper (Atom fun _ g => g.get p = none)) :
    Triple (AtRow (i,h)) (fromInput k ;; constVal v ;; c) Q ↔
      Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom fun _ => emp)) ∧
      Triple (AtRow (v,h)) c Q := by
  have erase (t : Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom fun _ => emp))) :
      Triple (AtRow (i,h)) (fromInput k ;; constVal v ;; c) Q ↔
        Triple (AtRow (v,h)) c Q := by
    have start : Triple (AtRow (i,h)) (constVal i) (AtRow (i,h)) := Triple.const _ _
    rw [← start.bind_point_iff,← seq_assoc,← seq_assoc,
      ((fromInput_prog k).discard_iff i v).mp t]
    exact (Triple.const _ _).bind_point_iff
  refine ⟨fun full => ?_,fun t => (erase t.1).mpr t.2⟩
  have t := recover_discard k fixed free hc (full.weaken vacant)
  exact ⟨t,(erase t).mp full⟩

/-- The last slot may be chosen *after* seeing the result group. No
address must be globally reserved, even on the selected input family.
The first-order source saves the caller's current argument lexically. -/
theorem split_discard (k : Var → Expr Loc) {P Q : Ctx Loc} (hc : Prog c)
    (room : ∃ r, P r ∧ ∀ s, Q s → ∀ x, r.has x →
      ∃ p, x.2.get p = none ∧ ∀ y, s.has y → y.2.get p = none) :
    Triple P (fromInput (fun x => [heap| {invoke k unit} ;; x]) ;; c) Q ↔
      Triple (UnitAtom emp) (fromInput k) (Upper (Atom fun _ => emp)) ∧ Triple P c Q := by
  let prefixCall := fromInput (fun x => [heap| {invoke k unit} ;; x])
  have erase (w : Triple (UnitAtom emp) (fromInput k) (Upper (Atom fun _ => emp))) :
      prefixCall ;; c = c := by
    rw [unit_emp] at w
    funext x
    change ((constVal .unit ;; fromInput k ;; constVal x.1) ;; c) x = _
    rw [((fromInput_prog k).discard_iff .unit x.1).mp w]
    change (pure (x.1,x.2) >>= c) = _
    rw [pure_bind]
  change Triple P (prefixCall ;; c) Q ↔ _
  refine ⟨fun full => ?_,fun t => by rw [erase t.1]; exact t.2⟩
  obtain ⟨r,pre,space⟩ := room
  obtain ⟨s,post,⟨w,f⟩,m,one⟩ := full.row_in_result pre
  obtain ⟨p,free,blank⟩ := space s post (w,f) m
  have test : Triple (AtRow (.unit,f)) (fromInput k ;; constVal w ;; c)
      (Upper (Atom fun _ g => g.get p = none)) := by
    apply (Triple.const (w,f) .unit).bind_point_iff.mp
    apply (one.weaken ?_).congr
    · intro u t x a
      have eq : x = (w,f) := (t x).mp a
      subst x
      rw [← seq_assoc,← seq_assoc]
      rfl
    · intro u t
      exact upper_atom.mpr fun y e => blank y (upper_atom.mp t e)
  have wait := ((split_discard_at k (i := .unit) (fun _ => rfl) hc free
      (fun _ z => z)).mp test).1
  rw [← unit_emp] at wait
  rw [erase wait] at full
  exact ⟨wait,full⟩

end HeapLang
end
end CSL
