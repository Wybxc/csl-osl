import CSL.HeapSyntax
import CSL.Fiber
import CSL.Coverage

/-! A client can return a cached bit or try to replace it. A refresh
supplier may block forever. The extra false reply used in its contract
is absent from the actual client. -/
namespace CSL.Cache
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

/-- The cache occupies a single cell. The full input Atom includes
both possible contents, the upper closure may also contain only one. -/
def stored (p : Value Loc) : HProp Loc := fun h => ∃ b, pt p (.bool b) h

def consistent (p : Value Loc) : Value Loc → HProp Loc :=
  fun v h => (∃ b, v = .bool b) ∧ pt p v h

def client (k : Var → Expr Loc) (p : Value Loc) : Comp Loc :=
  withParam (fun j x => choose [heap| !j]
    [heap| let: b := {invoke k (var x)} in j <- b ;; !j]) p

def install (p : Value Loc) : Comp Loc := input fun v => CSL.write p v ;; CSL.read p

theorem client_code (k : Var → Expr Loc) (p : Value Loc) :
    client k p = either (CSL.read p) (fromInput k ;; install p) := by
  funext x a z
  obtain ⟨v,h⟩ := x
  apply propext; apply exists_congr; intro b
  cases b
  · change (((Raw.letIn (Raw.val v) fun u => (k _).eval 1 (fun _ => u)).run ;;
      input fun w => (Raw.letIn (Raw.store (Raw.val p) (Raw.val w)) fun _ =>
        Raw.load (Raw.val p)).run) (v,h) a z) ↔ _
    simp only [Raw.let_val,Raw.seq_run,Raw.store_val,Raw.load_val]
    rfl
  · change (Raw.load (Raw.val p)).run (v,h) a z ↔ _
    rw [Raw.load_val]; rfl

/-- Reading the two possible old bits already realizes all allowed
final rows. The proof makes no use of the refresh supplier. -/
theorem cached (p : Loc) :
    Triple (UnitAtom (stored (.loc p))) (CSL.read (.loc p)) (Atom (consistent (.loc p))) := by
  apply Triple.image (fun x => ((x.2.get p).getD .unit,x.2))
  · intro r a x m d z
    obtain ⟨v,h⟩ := x
    obtain ⟨_,b,e⟩ := (a _).mp m
    rw [pt_loc] at e
    change h = Heap.cell p (.bool b) at e
    subst h
    simp only [Heap.get_cell,Option.getD_some]
    exact read_hit (Heap.get_cell ..) _ d _
  · intro r a y
    constructor
    · rintro ⟨x,m,rfl⟩
      obtain ⟨_,b,e⟩ := (a _).mp m
      have h : x.2 = Heap.cell p (.bool b) := by rw [pt_loc] at e; exact e
      simp only [row,consistent,h,Heap.get_cell,Option.getD_some,pt_loc]
      exact ⟨⟨b,rfl⟩,trivial⟩
    · rintro ⟨⟨b,m⟩,u⟩
      refine ⟨(.unit,y.2),(a _).mpr ⟨rfl,b,by rw [← m]; exact u⟩,Prod.ext ?_ rfl⟩
      rw [pt_loc] at u
      change y.2 = Heap.cell p y.1 at u
      simp [u]

private theorem install_bit (p : Loc) (old : Value Loc) :
    Triple (Upper (Atom fun v h => (∃ b, v = .bool b) ∧ h = Heap.cell p old))
      (install (.loc p)) (Upper (Atom (consistent (.loc p)))) := by
  apply Triple.rows
  rintro ⟨v,h⟩ ⟨⟨b,e⟩,d⟩
  change v = .bool b at e; change h = Heap.cell p old at d
  subst v; subst h
  unfold install; apply Triple.dispatch
  have t := (Triple.write (.loc p) old (.bool b) (.bool b)).bind (Triple.read (.loc p) _ _)
  rw [atom_cell,atom_cell] at t
  exact t.eachOut ⟨⟨b,rfl⟩,p,rfl,rfl⟩

/-- A supplier known to return a bit preserves cache consistency.
Any old bit is admissible. This step uses only ordinary Frame and Bind. -/
private theorem update {f : Comp Loc} (prog : Prog f)
    (t : Triple (UnitAtom emp) f (Upper (Atom (fun v h => (∃ b, v = .bool b) ∧ emp h))))
    (p : Loc) :
    Triple (Upper (UnitAtom (stored (.loc p)))) (f ;; install (.loc p))
      (Upper (Atom (consistent (.loc p)))) := by
  apply Triple.rows
  rintro ⟨v,h⟩ ⟨e,b,m⟩
  change v = .unit at e; rw [pt_loc] at m
  change h = Heap.cell p (.bool b) at m
  subst v; subst h
  rw [unit_emp] at t
  have u := (t.frame prog (· = Heap.cell p (.bool b))).strengthen
    (attach_empty .unit (Heap.cell p (.bool b)))
  rw [resource_empty_post] at u
  exact u.bind (install_bit p _)

variable {k : Var → Expr Loc}

private theorem read_some (p : Loc) : Triple (Upper (UnitAtom (stored (.loc p)))) (CSL.read (.loc p))
    (Upper (Atom (consistent (.loc p)))) := by
  apply Triple.rows
  rintro ⟨v,h⟩ ⟨e,b,m⟩
  change v = .unit at e; rw [pt_loc] at m
  change h = Heap.cell p (.bool b) at m
  subst v; subst h
  have t := Triple.read (.loc p) (.bool b) .unit
  rw [atom_cell,atom_cell] at t
  exact t.eachOut ⟨⟨b,rfl⟩,p,rfl,rfl⟩

/- The extra reply is confined to the proof. The actual supplier may
diverge on every call. The upper implementation preserves every outcome
of the client, including any faults. -/
variable (offer : Triple (UnitAtom emp) (either (fromInput k) (constVal (.bool false)))
    (Upper (Atom (fun v h => (∃ b, v = .bool b) ∧ emp h))))

include offer

private theorem bounds (p : Loc) :
    ∃ g, Below (CSL.read (.loc p)) (client k (.loc p)) ∧ Below (client k (.loc p)) g ∧
      Triple (Upper (UnitAtom (stored (.loc p)))) g (Upper (Atom (consistent (.loc p)))) := by
  rw [client_code]
  have add : Below (fromInput k) (either (fromInput k) (constVal (.bool false))) :=
    fun _ _ _ h => (either_eval ..).mpr (.inl h)
  have enlarged := update (.either (fromInput_prog k) (.constVal _)) offer p
  have t := (read_some p).either enlarged
  rw [plus_upper (fun _ h => h)] at t
  refine ⟨_,fun _ _ _ h => (either_eval ..).mpr (.inl h),?_,t.weaken (fun _ h => h.1)⟩
  intro x a z
  rw [either_eval,either_eval]
  exact Or.imp id (add.seq (Below.refl _) x a z)

/-- On any nonempty subfamily of old bits the client is safe, makes
progress and returns the bit stored on exit. -/
theorem safe (p : Loc) :
    Triple (Upper (UnitAtom (stored (.loc p)))) (client k (.loc p))
      (Upper (Atom (consistent (.loc p)))) := by
  obtain ⟨_,lo,hi,t⟩ := bounds offer p
  apply (t.bounds_of_below (read_some p) hi lo).consequence
  · exact fun r h => ⟨⟨r,Group.incl_refl _,h⟩,r,Group.incl_refl _,h⟩
  · rintro _ ⟨⟨_,a,_,b,m⟩,_⟩
    exact ⟨_,Group.incl_trans a b,m⟩

/-- With both old contents present the same implementation has an
exact postcondition. No independence or progress is assumed of k. -/
theorem both (p : Loc) :
    Triple (UnitAtom (stored (.loc p))) (client k (.loc p)) (Atom (consistent (.loc p))) := by
  obtain ⟨_,lo,hi,t⟩ := bounds offer p
  exact (cached p).between (t.strengthen (fun r h => ⟨r,Group.incl_refl _,h⟩))
    lo hi (tight_atom _)

theorem isolated (p : Loc) (R : HCtx Loc) :
    Triple (Sep (UnitAtom (stored (.loc p))) R) (client k (.loc p))
      (Sep (Atom (consistent (.loc p))) R) :=
  (both offer p).independent (withParam_prog _ _) (tight_atom _) R

end
end CSL.Cache
