import CSL.Refresh
import CSL.Reflection
import CSL.Scratch

/-! The weak supplier contract is also necessary. One prescribed
cache location and one old value suffice to recover it. -/
namespace CSL.Cache
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc] {k : Var → Expr Loc}

/-- The contract itself uses an ordinary public choice. -/
theorem guard_code (k : Var → Expr Loc) :
    fromInput (fun x => choose (k x) [heap| #false]) =
      either (fromInput k) (constVal (.bool false)) := by
  funext x a z; apply propext; apply exists_congr; intro b; cases b <;> rfl

theorem install_at {p : Loc} {h : Heap Loc} {w : Value Loc} (v : Value Loc)
    (own : h.get p = some w) (a : Allocator Loc) (z) :
    install (.loc p) (v,h) a z ↔ z = some (v,h.put p (some v)) := by
  have wr (y) : CSL.write (.loc p) v (v,h) a y ↔ y = some (.unit,h.put p (some v)) :=
    access_hit own _ _ _ _
  change (CSL.write (.loc p) v ;; CSL.read (.loc p)) (v,h) a z ↔ _
  rw [seq_single _ wr,read_hit (Heap.get_put ..)]

omit [InfiniteLoc Loc] in
private theorem boolean_back (s : Renaming Loc) (v : Value Loc)
    (ok : ∃ b, s.act v = .bool b) : ∃ b, v = .bool b := by
  obtain ⟨b,e⟩ := ok
  exact ⟨b,(s.twice v).symm.trans (congrArg s.act e)⟩

private theorem guard_bound (k : Var → Expr Loc) :
    Triple (UnitAtom emp) (either (fromInput k) (constVal (.bool false)))
      (Upper (Atom fun v h => (∃ d, v = .bool d) ∧ emp h)) ↔
    BoundedBy (AtRow (.unit,Heap.emp)) (fromInput k)
      (fun v h => (∃ d, v = .bool d) ∧ emp h) := by
  rw [unit_emp]
  have extra : Triple (AtRow (Value.unit,Heap.emp)) (constVal (.bool false))
      (Upper (Atom (Loc := Loc) fun v h => (∃ d, v = .bool d) ∧ emp h)) :=
    (Triple.const _ _).eachOut ⟨⟨false,rfl⟩,rfl⟩
  exact extra.either_iff_bound

/-- An equivalent test for suppliers uses the maximal policy and does
not require any successful exit. -/
theorem supplier_iff (k : Var → Expr Loc) :
    Triple (UnitAtom emp) (either (fromInput k) (constVal (.bool false)))
      (Upper (Atom fun v h => (∃ d, v = .bool d) ∧ emp h)) ↔
    ∀ z, fromInput k (.unit,Heap.emp) .allFree z →
      ∃ b, z = some (.bool b,Heap.emp) := by
  rw [guard_bound,(fromInput_prog k).bound_at]
  constructor
  · intro t z u
    obtain ⟨y,e,⟨b,m⟩,d⟩ := t z u
    exact ⟨b,e.trans (congrArg some (Prod.ext m d))⟩
  · intro t z u
    obtain ⟨b,m⟩ := t z u
    exact ⟨_,m,⟨b,rfl⟩,rfl⟩

/-- After installation the cache contains the reply. Even if the
previous contents have been overwritten we can recover the footprint
of the supplier's exit. A missing cache location would have faulted. -/
private theorem necessary (p : Loc) (b : Bool)
    (bound : ∀ z, client k (.loc p) (.unit,Heap.cell p (.bool b)) .allFree z →
      ∃ y, z = some y ∧ row (consistent (.loc p)) y) :
    Triple (UnitAtom emp) (either (fromInput k) (constVal (.bool false)))
      (Upper (Atom fun v h => (∃ d, v = .bool d) ∧ emp h)) := by
  rw [guard_bound]
  apply (bound_cell_iff k (i := .unit) (fun _ => rfl) p (.bool b) boolean_back
    (fun _ => True) trivial).mpr
  rw [(fromInput_prog k).bound_at]
  rw [client_code] at bound
  have branch (z) (m : (fromInput k ;; install (.loc p))
      (.unit,Heap.cell p (.bool b)) .allFree z) :=
    bound z ((either_eval ..).mpr (.inr m))
  have safe : ¬ (fromInput k ;; install (.loc p))
      (.unit,Heap.cell p (.bool b)) .allFree none := by
    intro bad; obtain ⟨_,e,_⟩ := branch none bad; contradiction
  intro z u
  cases z with
  | none => exact (safe (seq_fault.mpr (.inl u))).elim
  | some x =>
    obtain ⟨v,h⟩ := x
    cases own : h.get p with
    | none =>
      have bad : install (.loc p) (v,h) Allocator.allFree none :=
        seq_fault.mpr (.inl ((access_missing own ..).mpr rfl))
      exact (safe (seq_fault.mpr (.inr ⟨_,u,bad⟩))).elim
    | some w =>
      obtain ⟨y,e,good,pt'⟩ := branch _ (seq_normal.mpr
        ⟨_,u,(install_at v own _ _).mpr rfl⟩)
      cases Option.some.inj e
      rw [pt_loc] at pt'
      change h.put p (some v) = Heap.cell p v at pt'
      have frame := congrArg (fun f : Heap Loc => f.put p (some w)) pt'
      simp only [Heap.put_put,Heap.put_same own,Heap.cell] at frame
      exact ⟨_,rfl,good,w,trivial,p,rfl,frame⟩

/-- At a single location the exact two-bit contract characterizes
the admissible public suppliers. -/
theorem contract_iff (k : Var → Expr Loc) (p : Loc) :
    Triple (UnitAtom emp) (either (fromInput k) (constVal (.bool false)))
      (Upper (Atom fun v h => (∃ d, v = .bool d) ∧ emp h)) ↔
    Triple (UnitAtom (stored (.loc p))) (client k (.loc p)) (Atom (consistent (.loc p))) := by
  refine ⟨fun o => both o p,fun t => necessary p false ?_⟩
  let r : Cap Loc := ⟨fun x => x.1 = .unit ∧ stored (.loc p) x.2,
    (.unit,Heap.cell p (.bool false)),rfl,false,p,rfl,rfl⟩
  have init : UnitAtom (stored (.loc p)) r := fun _ => Iff.rfl
  exact t.boundedBy (fun _ h => upper_atom.mpr fun y m => (h y).mp m)
    init (x := (.unit,Heap.cell p (.bool false))) ⟨rfl,false,p,rfl,rfl⟩ _

/-- Even at one prescribed old bit, safety and consistency already
force this supplier contract. -/
theorem one_bit_iff (k : Var → Expr Loc) (p : Loc) (b : Bool) :
    Triple (UnitAtom emp) (either (fromInput k) (constVal (.bool false)))
      (Upper (Atom fun v h => (∃ d, v = .bool d) ∧ emp h)) ↔
    Triple (UnitAtom (pt (.loc p) (.bool b))) (client k (.loc p))
      (Upper (Atom (consistent (.loc p)))) := by
  rw [unit_cell]
  constructor
  · intro o
    apply (safe o p).strengthen
    intro r h
    rw [atRow_iff] at h; subst r
    apply upper_atom.mpr; rintro _ rfl
    exact ⟨rfl,b,p,rfl,rfl⟩
  · intro t
    apply necessary p b
    exact t.boundedBy (fun _ h => h) (r := Group.one (.unit,Heap.cell p (.bool b)))
      (fun _ => Iff.rfl) rfl _

end
end CSL.Cache
