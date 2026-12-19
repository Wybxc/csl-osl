import CSL.PolicyPairs
import CSL.Steps

/-! Scope tests for contracts on open expressions. All statements use
the existing Triple and public first-order terms. The intermediate
visible value is either the result alone or an explicitly returned pair. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- A separately scoped body gets exactly the argument expression's
result, with the heap and allocator threaded by the original bind. -/
theorem fromInput_invoke (e k : Var → Expr Loc) :
    fromInput (fun x => invoke k (e x)) = fromInput e ;; fromInput k := rfl

theorem fromInput_var : fromInput (Loc := Loc) var = ret id := rfl

theorem fromInput_choices {I : Type} [Nonempty I] (e : I → Var → Expr Loc) :
    fromInput (fun x => choices fun i => e i x) = choice (fun i => fromInput (e i)) := rfl

/-- Passing the original input alongside the result is an ordinary
pair expression. The right operand runs once before the pure variable. -/
theorem fromInput_pair (e : Var → Expr Loc) :
    fromInput (fun x => pair (var x) (e x)) =
      input (fun v => fromInput e ;; ret (Value.pair v)) := by
  funext x
  unfold fromInput pair input var
  dsimp only
  simp only [Raw.binary,Raw.let_val,Raw.let_run]
  rfl

/-- The only equation needed to replace a lexical use with a
separately scoped call is its behavior on actual pairs. -/
private theorem factor (v : Value Loc) (e : Raw.Expr Loc) (k : Value Loc → Raw.Expr Loc)
    (g : Comp Loc) (acts : ∀ y h, g (.pair v y,h) = (k y).run (y,h)) :
    (Raw.letIn e k).run = (e.run ;; ret (Value.pair v)) ;; g := by
  rw [Raw.let_run,seq_assoc]
  congr 1
  funext ⟨y,h⟩
  change (k y).run (y,h) = (pure (Value.pair v y,h) >>= g)
  rw [pure_bind,acts]

theorem compare_pair (e : Var → Expr Loc) :
    fromInput (fun x => [heap| let: y := {e x} in x = y]) =
      fromInput (fun x => [heap| (x,{e x})]) ;;
      fromInput (fun z => [heap| Fst z = Snd z]) := by
  rw [fromInput_pair]
  funext x
  unfold fromInput letIn input seq
  dsimp only [bindAt]
  apply congrFun (factor _ _ _ _ ?_) x
  intro y h
  change (Raw.equal (Raw.project true (Raw.val (.pair x.1 y)))
    (Raw.project false (Raw.val (.pair x.1 y)))).run (.pair x.1 y,h) =
    (Raw.equal (Raw.val x.1) (Raw.val y)).run (y,h)
  simp only [Raw.project_pair,ite_true,Bool.false_eq_true,ite_false]
  exact Raw.Expr.closed _ _ _ _

section Flags
open Requery Classical

private theorem flag_test (b : Bool) :
    fromInput (Loc := Loc) (fun x => [heap| x = {bool b}]) =
      ret (fun x => Value.bool (decide (x = .bool b))) := by
  funext x
  change (Raw.equal (Raw.val x.1) (Raw.val (.bool b))).run x = _
  rw [Raw.equal,Raw.binary_val]; rfl

/-- Identity and negation are both permutations on the two flags.
They satisfy this same exact contract on the whole two-row group. -/
theorem permute_flags (b : Bool) :
    Triple (Atom (Function.curry (bothFlags (Loc := Loc)).has))
      (fromInput fun x => [heap| x = {bool b}]) (Atom (Function.curry bothFlags.has)) := by
  rw [flag_test]
  apply Triple.ret
  intro r m
  rw [atom_has] at m
  subst r
  intro z
  change _ ↔ bothFlags.has z
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨u,rfl⟩
    refine ⟨flagRow (if b then u else !u),⟨_,rfl⟩,?_⟩
    cases b <;> cases u <;> simp [flagRow]

/-- The pair records which old bit produced which new bit. -/
theorem paired_flags (b : Bool) :
    Triple (Atom (Function.curry (bothFlags (Loc := Loc)).has))
      (fromInput fun x => [heap| (x,x = {bool b})])
      (Atom fun z h => ∃ u : Bool, z = .pair (.bool u) (.bool (u == b)) ∧ emp h) := by
  rw [fromInput_pair,flag_test]
  apply Triple.image (fun x => (Value.pair x.1 (.bool (decide (x.1 = .bool b))), x.2))
  · intro _ _ x _ a z
    change ((pure (Value.bool (decide (x.1 = .bool b)),x.2) >>= ret (.pair x.1)) :
      Collect Loc) a z ↔ _
    rw [pure_bind]; rfl
  · intro r m
    rw [atom_has] at m
    subst r
    rintro ⟨v,h⟩
    constructor
    · rintro ⟨_,⟨u,rfl⟩,e⟩
      cases e
      exact ⟨u,by cases u <;> cases b <;> simp [flagRow],rfl⟩
    · rintro ⟨u,rfl,rfl⟩
      exact ⟨flagRow u,⟨_,rfl⟩,by cases u <;> cases b <;> simp [flagRow]⟩

/-- The comparison observes opposite singleton results for the
two implementations. Its proof uses the pair contract at the cut. -/
theorem compare_flags (b : Bool) :
    Triple (Atom (Function.curry (bothFlags (Loc := Loc)).has))
      (fromInput fun x => [heap| let: y := x = {bool b} in x = y]) (AtRow (flagRow b)) := by
  rw [compare_pair]
  apply (paired_flags b).bind
  apply Triple.image (fun _ => flagRow b)
  · intro r m x h
    obtain ⟨u,e,d⟩ := (m x).mp h
    have eq : x = (.pair (.bool u) (.bool (u == b)),Heap.emp) := Prod.ext e d
    subst x
    let v : Value Loc := .pair (.bool u) (.bool (u == b))
    intro a z
    change (Raw.equal (Raw.project true (Raw.val v))
      (Raw.project false (Raw.val v))).run _ a z ↔ _
    simp only [v, Raw.project_pair,ite_true,Bool.false_eq_true,ite_false,Raw.equal,Raw.binary_val]
    have bit : decide (Value.bool (Loc := Loc) u = .bool (u == b)) = b := by
      cases u <;> cases b <;> simp
    rw [bit]; rfl
  · intro r _ y
    obtain ⟨x,h⟩ := r.live
    exact ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨x,h,e⟩⟩

end Flags

/-- Both sides include faults, empty outcomes and all effects of e.
Only the old pointer is retained. No result is recomputed. -/
theorem release_pair (e : Var → Expr Loc) :
    fromInput (fun x => [heap| let: y := {e x} in Free x ;; y]) =
      fromInput (fun x => [heap| (x,{e x})]) ;;
      fromInput (fun z => [heap| Free (Fst z) ;; Snd z]) := by
  rw [fromInput_pair]
  funext x
  unfold fromInput letIn input seq
  dsimp only [bindAt]
  apply congrFun (factor _ _ _ _ ?_) x
  intro y h
  change (Raw.letIn (Raw.release (Raw.project true (Raw.val (.pair x.1 y))))
    (fun _ => Raw.project false (Raw.val (.pair x.1 y)))).run (.pair x.1 y,h) =
    (Raw.letIn (Raw.release (Raw.val x.1)) (fun _ => Raw.val y)).run (y,h)
  simp only [Raw.project_pair,ite_true,Bool.false_eq_true,ite_false]
  exact Raw.Expr.closed _ _ _ _

theorem load_pair (w : Value Loc) :
    Triple (Upper (Atom fun p => pt p w))
      (fromInput fun p => [heap| (p,!p)])
      (Upper (Atom fun z h => ∃ p, z = .pair p w ∧ pt p w h)) := by
  apply Triple.rows
  rintro ⟨p,h⟩ ⟨q,e,d⟩
  change p = _ at e
  change h = _ at d
  subst p h
  suffices t : Triple (AtRow (.loc q,Heap.cell q w)) (fromInput fun p => [heap| (p,!p)])
      (AtRow (.pair (.loc q) w,Heap.cell q w)) from t.eachOut ⟨_,rfl,q,rfl,rfl⟩
  apply Triple.point
  intro a z
  change (Raw.binary Value.pair (Raw.val (.loc q)) (Raw.load (Raw.val (.loc q)))).run _ _ _ ↔ _
  rw [Raw.binary,Raw.let_run,Raw.load_val,seq_single _ (read_hit (Heap.get_cell ..) _ a)]
  simp only [input,Raw.let_val]
  rfl

theorem release_saved (w : Value Loc) :
    Triple (Upper (Atom fun z h => ∃ p, z = .pair p w ∧ pt p w h))
      (fromInput fun z => [heap| Free (Fst z) ;; Snd z]) (AtRow (w,.emp)) := by
  rw [← upper_atRow (w,.emp)]
  apply Triple.rows
  rintro ⟨v,h⟩ ⟨p,e,q,d,u⟩
  change v = _ at e
  change h = _ at u
  subst v p h
  change Triple _ _ (Upper (AtRow (w,.emp)))
  rw [upper_atRow]
  have t := Triple.free (.loc q) w (.pair (.loc q) w)
  rw [atom_cell,unit_emp] at t
  apply (t.bind (Triple.const _ w)).congr
  intro r a z m
  have eq : z = (.pair (.loc q) w, Heap.cell q w) := (a z).mp m
  subst z
  let v : Value Loc := .pair (.loc q) w
  change _ = (Raw.letIn (Raw.release (Raw.project true (Raw.val v)))
    (fun _ => Raw.project false (Raw.val v))).run _
  simp only [v,Raw.project_pair,ite_true,Bool.false_eq_true,ite_false,Raw.seq_run,Raw.free_val]
  rfl

/-- A concrete lexical program is proved using a cut on a pair. -/
theorem load_release (w : Value Loc) :
    Triple (Upper (Atom fun p => pt p w))
      (fromInput fun p => [heap| let: y := !p in Free p ;; y]) (AtRow (w,.emp)) := by
  rw [release_pair]
  exact (load_pair w).bind (release_saved w)

/-- The scoped call can be installed after allocation without
committing the specification to any particular fresh address. -/
theorem buffer (n : Int) :
    Triple (UnitAtom (Loc := Loc) emp)
      (invoke (fun p => [heap| let: y := !p in Free p ;; y]) [heap| ref #n]).run
      (AtRow (.int n,.emp)) := by
  rw [invoke_run,unit_emp]
  change Triple _ ((Raw.ref (Raw.val (.int n))).run ;; _) _
  rw [Raw.ref_val]
  exact (Triple.alloc _ _).bind (load_release _)

theorem buffer_frame (n : Int) (F : HProp Loc) :
    Triple (Resource F (UnitAtom emp))
      (invoke (fun p => [heap| let: y := !p in Free p ;; y]) [heap| ref #n]).run
      (Resource F (AtRow (.int n,.emp))) :=
  (buffer n).frame (Expr.program _) F

/-- The test fetches the old flag and clears the cell before the
branch. The two required outcomes come from distinct inputs. -/
theorem clear_branch (p : Value Loc) :
    let entry := fun b => Atom fun v h => v = p ∧ pt p (.bool b) h
    let exit := fun i => Atom fun v h => v = .int i ∧ pt p (.bool false) h
    Triple (Plus (entry true) (entry false))
      (fromInput fun x => [heap| if: (let: b := !x in x <- #false ;; b) then #1 else #0])
      (Plus (exit 1) (exit 0)) := by
  intro entry exit
  let test (x : Var) : Expr Loc := [heap| let: b := !x in x <- #false ;; b]
  let pick (b : Var) : Expr Loc := [heap| if: b then #1 else #0]
  let mid := fun b => Atom fun v h => v = .bool b ∧ pt p (.bool false) h
  have split :
      (fromInput fun x => [heap| if: {test x} then #1 else #0]) =
        fromInput test ;; fromInput pick := by
    funext x
    change (Raw.ifThenElse _ (Raw.val (.int 1)) (Raw.val (.int 0))).run x = _
    rw [Raw.if_let]; rfl
  have take (b : Bool) : Triple (entry b) (fromInput test) (mid b) := by
    apply Triple.of_pt
    rintro q rfl
    unfold mid
    rw [atom_cell]
    apply Triple.point
    intro a z
    let adr := Value.loc q
    let set := Raw.store (Raw.val adr) (Raw.val (.bool false))
    change (Raw.letIn (Raw.load (Raw.val adr))
      (fun y => Raw.letIn set (fun _ => Raw.val y))).run _ _ _ ↔ _
    rw [Raw.let_run,Raw.load_val,seq_single _ (read_hit (Heap.get_cell ..) _ a)]
    simp only [input,Raw.seq_run,set,Raw.store_val]
    have writeStep (w) : CSL.write adr (.bool false) (.bool b,Heap.cell q (.bool b)) a w ↔
        w = some (.unit,Heap.cell q (.bool false)) := by
      unfold adr
      rw [CSL.write,access_hit (Heap.get_cell ..)]
      simp [Heap.cell]
    rw [seq_single _ writeStep]
    rfl
  have out (b : Bool) : Triple (mid b) (fromInput pick) (exit (if b then 1 else 0)) := by
    apply Triple.of_pt
    rintro q rfl
    unfold exit
    rw [atom_cell]
    apply Triple.point
    intro a z
    change (Raw.ifThenElse (Raw.val (.bool b)) (Raw.val (.int 1)) (Raw.val (.int 0))).run _ _ _ ↔ _
    rw [Raw.if_bool]; cases b <;> rfl
  change Triple _ (fromInput fun x => [heap| if: {test x} then #1 else #0]) _
  rw [split]
  exact ((take true).plus (take false)).bind ((out true).plus (out false))

/-- Ordinary reading only needs the joint row assertion. It can
forget the pointer in the postcondition. -/
theorem load_input (w : Value Loc) :
    Triple (Upper (Atom fun p => pt p w)) (fromInput fun p => [heap| !p])
      (Upper (Atom fun v h => v = w ∧ ∃ p, pt p w h)) := by
  apply (Triple.readInput w).congr
  intro _ _ x _
  change _ = (Raw.load (Raw.val x.1)).run x
  rw [Raw.load_val]; rfl

/-- No predicate of the two projections, even an arbitrary joint
predicate on the full sets of values and heaps, can serve as the cut
between allocation and reading the new cell. -/
theorem allocation_needs_pairing (w : Value Loc) {M : Ctx Loc}
    (first : Triple (UnitAtom emp) (alloc w) M)
    (next : Triple M (fromInput fun p => [heap| !p]) (fun _ => True)) :
    ¬ ∃ H : (Value Loc → Prop) → (Heap Loc → Prop) → Prop, ∀ r : Cap Loc,
      M r ↔ H (fun v => ∃ h, r.has (v,h)) (fun h => ∃ v, r.has (v,h)) := by
  rintro ⟨H,definition⟩
  obtain ⟨p,_⟩ := InfiniteLoc.fresh ([] : List Loc)
  obtain ⟨q,ne⟩ := InfiniteLoc.fresh [p]
  have diff : q ≠ p := by simpa using ne
  obtain ⟨r,h,m⟩ := first.test .allFree (.unit,.emp) (by rw [unit_emp]; exact fun _ => Iff.rfl)
  have hit (u : Loc) : r.has (.loc u,Heap.cell u w) := (h.mem _).mp ⟨u,rfl,rfl⟩
  let bad := (Value.loc q,Heap.cell p w)
  let s := r.union (Group.one bad)
  have a : (fun v => ∃ g, s.has (v,g)) = fun v => ∃ g, r.has (v,g) := by
    funext v; apply propext
    constructor
    · rintro ⟨g,u|u⟩
      · exact ⟨g,u⟩
      · have e : v = .loc q := congrArg Prod.fst u
        exact ⟨_,e.symm ▸ hit q⟩
    · exact fun ⟨g,u⟩ => ⟨g,.inl u⟩
  have b : (fun g => ∃ v, s.has (v,g)) = fun g => ∃ v, r.has (v,g) := by
    funext g; apply propext
    constructor
    · rintro ⟨v,u|u⟩
      · exact ⟨v,u⟩
      · have e : g = Heap.cell p w := congrArg Prod.snd u
        exact ⟨_,e.symm ▸ hit p⟩
    · exact fun ⟨v,u⟩ => ⟨v,.inl u⟩
  have ms : M s := by rw [definition,a,b]; exact (definition r).mp m
  obtain ⟨_,safe,_⟩ := next.run (fixed_sees .allFree s) ms
  apply step_safe safe (a := .allFree) (x := bad) ⟨rfl,bad,.inr rfl,rfl⟩
  change (Raw.load (Raw.val (.loc q))).run bad _ _
  rw [Raw.load_val]
  have miss : (Heap.cell p w).get q = none := Heap.get_other _ _ diff
  exact (access_missing miss (fun t => (t,some t)) ..).mpr rfl

end
end CSL.HeapLang
