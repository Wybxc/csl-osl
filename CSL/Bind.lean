import CSL.Cut
import CSL.Primitives

/-! Cutting a computation at a returned value. A fixed-argument call
starts on heaps with the unit convention. There is no demand that two
different arguments should establish the same final postcondition. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {P M Q : Ctx Loc} {f g : Comp Loc}

/-- A pure return changes a known interface value and preserves all
heaps of the atom. The mathematical function is used in the proof. -/
theorem Triple.retAt (a : Value Loc) (F : HProp Loc) (e : Value Loc → Value Loc) :
    Triple (Atom fun v h => v = a ∧ F h) (CSL.ret e)
      (Atom fun v h => v = e a ∧ F h) := by
  apply Triple.ret
  intro r t y
  constructor
  · rintro ⟨x,u,rfl⟩
    obtain ⟨v,h⟩ := (t x).mp u
    exact ⟨congrArg e v,h⟩
  · rintro ⟨v,u⟩
    exact ⟨(a,y.2),(t _).mpr ⟨rfl,u⟩,Prod.ext v rfl⟩

/-- Fixed argument at the call site, or the very same argument on
all input rows. No allocator is forgotten in either direction. -/
theorem Triple.fixed_arg (v : Value Loc) (F : HProp Loc) :
    Triple (UnitAtom F) (constVal v ;; g) Q ↔
      Triple (Atom fun w h => w = v ∧ F h) g Q := by
  constructor
  · intro t
    apply ((Triple.retAt v F (fun _ => .unit)).bind t).congr
    intro r h x hx
    have eq := ((h x).mp hx).1
    change (pure (.unit,x.2) >>= (constVal v ;; g)) = g x
    rw [pure_bind]
    change (pure (v,x.2) >>= g) = g x
    rw [pure_bind,← eq]
  · exact fun t => (Triple.retAt .unit F (fun _ => v)).bind t

variable [Nonempty I] {A D : I → Ctx Loc}

/-- A sufficient rule for any nonempty cover by known values.
Labels can repeat and contributions can overlap. -/
theorem Triple.bind_values {k : Value Loc → Comp Loc} (v : I → Value Loc)
    (first : Triple P f (SumOf A))
    (atValue : ∀ i, A i ⊢ᶜ Upper (Atom fun u _ => u = v i))
    (body : ∀ i, Triple (A i) (k (v i)) (D i))
    (join : SumOf D ⊢ᶜ Q) : Triple P (f ;; input k) Q :=
  first.bind ((Triple.sumOf (fun i => (body i).inputAt (k := k) (atValue i))).weaken join)

/-- Merge the actual indexed witnesses. Overlapping contributions
retain all their policy-row pairs, including distinct policies at a row. -/
theorem sumOf_reach :
    SumOf (fun i => Reach (A i) g) ⊢ᶜ Reach (SumOf A) g := by
  rintro _ ⟨s,rfl,u⟩
  obtain ⟨X,e⟩ := Classical.axiomOfChoice u
  obtain ⟨r,b⟩ := Classical.axiomOfChoice (fun i => (e i).1)
  let Y : Collect Loc := fun a z => ∃ i, X i a z
  have h : Sees Y (Group.merge r) := by
    constructor
    · rintro ⟨a,i,bad⟩
      exact (b i).1.safe ⟨a,bad⟩
    · intro x
      constructor
      · rintro ⟨a,i,hx⟩
        exact ⟨i,seen (b i).1 hx⟩
      · rintro ⟨i,m⟩
        obtain ⟨a,hx⟩ := origin (b i).1 m
        exact ⟨a,i,hx⟩
  refine ⟨Y,⟨_,h,r,rfl,fun i => (b i).2⟩,sees_extend h ?_ ?_⟩
  · rintro a x ⟨i,hx⟩
    exact step_safe (e i).2 hx
  · intro y; constructor
    · rintro ⟨i,hy⟩
      obtain ⟨a,x,hx,w⟩ := (exit_iff (e i).2 y).mp hy
      exact ⟨a,x,⟨i,hx⟩,w⟩
    · rintro ⟨a,x,⟨i,hx⟩,w⟩
      exact ⟨i,(exit_iff (e i).2 y).mpr ⟨a,x,hx,w⟩⟩

/-- The precise extra price of proving each contribution by an
ordinary triple is that every contribution must itself be valid.
The characterization ranges over all semantic context assertions. -/
theorem sumOf_iff :
    (∃ B : I → Ctx Loc, (∀ i, Triple (A i) g (B i)) ∧ SumOf B ⊢ᶜ Q) ↔
    Triple (SumOf A) g Q ∧ ∀ i, Triple (A i) g (fun _ => True) := by
  constructor
  · rintro ⟨B,t,h⟩
    exact ⟨(Triple.sumOf t).weaken h,fun i => (t i).weaken (fun _ _ => trivial)⟩
  · rintro ⟨t,u⟩
    refine ⟨fun i => Reach (A i) g,?_,?_⟩
    · intro i X h
      obtain ⟨s,m,_⟩ := u i X h
      exact ⟨s,m,X,h,m⟩
    · intro s h
      exact reach_le t (sumOf_reach h)

/-- Using an identical postcondition for each part and discarding the
sum is uniformly valid over arbitrary covers precisely for union-closed
postconditions. A particular cover only needs its own entailment. -/
theorem common_post_iff :
    (∀ (J : Type) [Nonempty J] (B : J → Ctx Loc) (c : Comp Loc),
      (∀ j, Triple (B j) c Q) → Triple (SumOf B) c Q) ↔ Fusion Q ⊢ᶜ Q := by
  constructor
  · rintro all r ⟨J,ne,b⟩
    letI : Nonempty J := ne
    have t := all J (fun _ => Q) (ret id) (fun _ => Triple.identity Q)
    have h := t (spread r) ⟨r,spread_sees r,b⟩
    have id' : extend (ret id) (spread r) = spread r := by
      change (spread r >>= pure) = _
      rw [bind_pure]
    rw [id'] at h
    exact (sat_iff (spread_sees r) Q).mp h
  · intro close J ne B c u
    exact (Triple.sumOf u).weaken (fun r h => close ⟨J,ne,h⟩)

/-- The first post specifies the complete value support and heap
contributions. For distinct labels these contributions are the fibers. The second premises are ordinary fixed calls
with only a heap precondition. -/
theorem Triple.bind_fixed (v : I → Value Loc) (F : I → HProp Loc)
    (first : Triple P f (SumOf fun i => Atom fun w h => w = v i ∧ F i h))
    (body : ∀ i, Triple (UnitAtom (F i)) (constVal (v i) ;; g) (D i))
    (join : SumOf D ⊢ᶜ Q) : Triple P (f ;; g) Q :=
  first.bind ((Triple.sumOf (fun i => (Triple.fixed_arg _ _).mp (body i))).weaken join)

theorem Cap.nonempty_values (r : Cap Loc) : Nonempty {v : Value Loc // ∃ h, r.has (v,h)} := by
  obtain ⟨x,m⟩ := r.live
  exact ⟨x.1,x.2,m⟩

attribute [local instance] Cap.nonempty_values

/-- No absent values, and no residual rows outside the support. -/
theorem atom_fibers (r : Cap Loc) :
    Atom (Function.curry r.has) =
      SumOf (fun j : {v : Value Loc // ∃ h, r.has (v,h)} =>
        Atom fun w h => w = j.val ∧ r.has (j.val,h)) := by
  funext u; apply propext; rw [atom_has]
  constructor
  · rintro rfl
    let piece (j : {v : Value Loc // ∃ h, u.has (v,h)}) : Cap Loc :=
      ⟨fun x => x.1 = j.val ∧ u.has (j.val,x.2),by
        obtain ⟨h,m⟩ := j.property
        exact ⟨(j.val,h),rfl,m⟩⟩
    refine ⟨piece,Group.ext ?_,fun _ _ => Iff.rfl⟩
    rintro ⟨v,h⟩
    exact ⟨fun m => ⟨⟨v,h,m⟩,rfl,m⟩,by rintro ⟨j,e,m⟩; change v = j.val at e; exact e.symm ▸ m⟩
  · rintro ⟨s,rfl,h⟩
    apply Group.ext
    rintro ⟨v,g⟩
    constructor
    · rintro ⟨j,m⟩
      obtain ⟨e,q⟩ := (h j (v,g)).mp m
      change v = j.val at e
      exact e.symm ▸ q
    · intro m
      exact ⟨⟨v,g,m⟩,(h _ _).mpr ⟨rfl,m⟩⟩

theorem fixed_fibers_iff (r : Cap Loc) :
    (∃ B : {v : Value Loc // ∃ h, r.has (v,h)} → Ctx Loc,
      (∀ j, Triple (UnitAtom fun h => r.has (j.val,h)) (constVal j.val ;; g) (B j)) ∧
        SumOf B ⊢ᶜ Q) ↔
    Triple (Atom (Function.curry r.has)) g Q ∧
      ∀ j : {v : Value Loc // ∃ h, r.has (v,h)},
        Triple (UnitAtom fun h => r.has (j.val,h)) (constVal j.val ;; g) (fun _ => True) := by
  simp only [Triple.fixed_arg,atom_fibers r]
  exact sumOf_iff

/-- A heap-group assertion at the unit input already has an encoding
by separation from the unit/empty row. -/
theorem unit_sep (H : HCtx Loc) (r : Cap Loc) :
    Sep (UnitAtom emp) H r ↔ H (r.image Prod.snd) ∧ ∀ x, r.has x → x.1 = .unit := by
  rw [unit_emp]
  constructor
  · rintro ⟨s,t,_,rfl,p,h⟩
    rw [atRow_iff] at p; subst s
    constructor
    · have e : (tensor (Group.one (Value.unit,Heap.emp)) t).image Prod.snd = t := by
        apply Group.ext
        intro g
        constructor
        · rintro ⟨_,⟨_,f,rfl,hf,rfl⟩,rfl⟩
          simpa [attach] using hf
        · intro hg
          exact ⟨_,⟨_,g,rfl,hg,rfl⟩,by simp [attach]⟩
      rw [e]; exact h
    · rintro _ ⟨_,_,rfl,_,rfl⟩; rfl
  · rintro ⟨h,u⟩
    refine ⟨Group.one (.unit,Heap.emp),r.image Prod.snd,?_,?_,fun _ => Iff.rfl,h⟩
    · rintro _ _ rfl _; exact Heap.emp_disj _
    · apply Group.ext
      intro x
      constructor
      · intro hx
        exact ⟨_,x.2,rfl,⟨x,hx,rfl⟩,Prod.ext (u x hx) (Heap.emp_join _).symm⟩
      · rintro ⟨_,_,rfl,⟨y,hy,rfl⟩,rfl⟩
        have e : attach (Value.unit,Heap.emp) y.2 = y :=
          Prod.ext (u y hy).symm (Heap.emp_join _)
        rw [e]; exact hy

/-- For a closed computation the heap-only input convention preserves
arbitrary group assertions, including joint lower bounds. -/
theorem Triple.heap_input (H : HCtx Loc) (closed : noArg g) :
    Triple (Sep (UnitAtom emp) H) g Q ↔
      Triple (fun r => H (r.image Prod.snd)) g Q := by
  constructor
  · intro t
    have reset : Triple (fun r => H (r.image Prod.snd))
        (constVal .unit) (Sep (UnitAtom emp) H) := by
      apply Triple.ret
      intro r h
      apply (unit_sep H _).mpr
      refine ⟨?_,by rintro _ ⟨_,_,rfl⟩; rfl⟩
      have e : (r.image (fun x => (Value.unit (Loc := Loc),x.2))).image Prod.snd = r.image Prod.snd := by
        apply Group.ext
        intro g
        constructor
        · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩; exact ⟨x,m,rfl⟩
        · rintro ⟨x,m,rfl⟩; exact ⟨_,⟨x,m,rfl⟩,rfl⟩
      rw [e]; exact h
    apply (reset.bind t).congr
    intro _ _ x _
    change (pure (.unit,x.2) >>= g) = _
    rw [pure_bind]; exact closed _ _ _
  · intro t; exact t.strengthen (fun r h => ((unit_sep H r).mp h).1)

theorem Triple.on_groups :
    Triple M g Q ↔ ∀ r, M r → Triple (Atom (Function.curry r.has)) g Q := by
  constructor
  · intro t r m
    exact t.strengthen (by intro s b; rw [atom_has] at b; exact b.symm ▸ m)
  · rintro t X ⟨r,h,m⟩
    exact (t r m).run h (fun _ => Iff.rfl)

/-- The order of quantifiers keeps cross-value constraints: select a
whole possible intermediate group before choosing the family B. -/
theorem fixed_cut_iff :
    (∃ M : Ctx Loc, Triple P f M ∧ ∀ r, M r →
      ∃ B : {v : Value Loc // ∃ h, r.has (v,h)} → Ctx Loc,
        (∀ j, Triple (UnitAtom fun h => r.has (j.val,h)) (constVal j.val ;; g) (B j)) ∧
        SumOf B ⊢ᶜ Q) ↔
    HasCut P f g Q ∧ ∀ r, Reach P f r →
      ∀ j : {v : Value Loc // ∃ h, r.has (v,h)},
        Triple (UnitAtom fun h => r.has (j.val,h)) (constVal j.val ;; g) (fun _ => True) := by
  constructor
  · rintro ⟨M,t,h⟩
    refine ⟨⟨M,t,Triple.on_groups.mpr fun r m => ((fixed_fibers_iff r).mp (h r m)).1⟩,?_⟩
    exact fun r u => ((fixed_fibers_iff r).mp (h r (reach_le t u))).2
  · rintro ⟨⟨M,t,u⟩,live⟩
    refine ⟨Reach P f,(t.bind u).reach,fun r h => (fixed_fibers_iff r).mpr ?_⟩
    exact ⟨Triple.on_groups.mp u r (reach_le t h),live r h⟩

end
end CSL
