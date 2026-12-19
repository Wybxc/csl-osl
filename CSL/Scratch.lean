import CSL.Primitives

/-! A temporary buffer is allocated, filled, read, then released. The caller
chooses the public reply function. An address can be data even after release.
The contract proof uses cell triples. The separate execution equation is for
checking counterexamples where the allocator matters. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {x y : Row Loc} {a : Allocator Loc} {c k : Comp Loc}
  {P Q : Ctx Loc}

theorem seq_single (k : Comp Loc) (e : ∀ z, c x a z ↔ z = some y) (z) :
    (c ;; k) x a z ↔ k y a z := by
  change (c x a >>= fun w => k w a) z ↔ _
  simp only [Outcome.bind_mem,e,reduceCtorEq,and_false,false_or,Option.some.injEq,exists_eq_left]

/-- A raw calculation shared by the two public pointer clients.
The response function only describes the denotation of the last step. -/
theorem alloc_free_eval (init : Value Loc) (reply : Value Loc → Value Loc)
    (x : Row Loc) (a : Allocator Loc) (z) :
    (alloc init ;; input fun q => free q ;; constVal (reply q)) x a z ↔
      ∃ q, a.offers x.2 q ∧ z = some (reply (.loc q),x.2) := by
  have pop (q) (m : a.offers x.2 q) (y) :
      CSL.free (.loc q) (.loc q,x.2.put q (some init)) a y ↔ y = some (.unit,x.2) := by
    rw [CSL.free,access_hit (Heap.get_put ..)]
    simp [Heap.put_same (a.clear m)]
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨q,u,e⟩,t⟩)
    · contradiction
    · cases Option.some.inj e
      exact ⟨q,u,(seq_single (constVal (reply (.loc q))) (pop q u) _).mp t⟩
  · rintro ⟨q,u,t⟩
    refine .inr ⟨_,⟨q,u,rfl⟩,?_⟩
    exact (seq_single (constVal (reply (.loc q))) (pop q u) _).mpr t

namespace Scratch
def finish (p : Value Loc) (reply : Value Loc → Value Loc → Value Loc) : Comp Loc :=
  input fun w => free p ;; constVal (reply p w)
def fill (p : Value Loc) (w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) : Comp Loc :=
  write p w ;; read p ;; finish p reply
def run (init w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) : Comp Loc :=
  alloc init ;; input (fun p => fill p w reply)

theorem program (init w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) : Prog (run init w reply) :=
  .seq (.alloc _) (.input fun _ => .seq (.seq (.write _ _) (.read _))
    (.input fun _ => .seq (.free _) (.constVal _)))

theorem fill_cell (p init w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) :
    Triple (Atom (fun u h => u = p ∧ pt p init h)) (fill p w reply)
      (AtRow (reply p w,Heap.emp)) := by
  apply ((Triple.write p init w p).bind (Triple.read p w Value.unit)).bind
  unfold finish
  apply Triple.inputAt (v := w)
  · apply (Triple.free p w w).bind
    rw [unit_emp]; exact Triple.const _ _
  · intro r m; apply upper_atom.mpr
    intro x h; exact ((m x).mp h).1

theorem contract (v init w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) {q : Value Loc → HProp Loc}
    (post : ∀ p : Loc, q (reply (Value.loc p) w) Heap.emp) :
    Triple (AtRow (v,Heap.emp)) (run init w reply) (Upper (Atom q)) := by
  apply Triple.withCell
  intro p; apply Triple.of_pt; rintro a rfl
  have t := fill_cell (Value.loc a) init w reply
  rw [atom_cell] at t
  exact t.eachOut (post a)

theorem hidden (v init w : Value Loc) (g : Value Loc → Value Loc) :
    Triple (AtRow (v,Heap.emp)) (run init w (fun _ u => g u)) (AtRow (g w,Heap.emp)) :=
  (contract v init w (fun _ u => g u) (q := fun v h => (v,h) = (g w,Heap.emp))
    (fun _ => rfl)).only (fun _ e => e)

theorem fill_eval (p : Loc) (h : Heap Loc) (clear : h.get p = none)
    (init w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) (a : Allocator Loc) (z) :
    fill (Value.loc p) w reply (Value.loc p,h.put p (some init)) a z ↔ z = some (reply (Value.loc p) w,h) := by
  have wr (t) : write (Value.loc p) w (Value.loc p,h.put p (some init)) a t ↔
      t = some (Value.unit,h.put p (some w)) := by
    rw [write,access_hit (Heap.get_put ..)]
    simp
  have fr (t) : free (Value.loc p) (w,h.put p (some w)) a t ↔ t = some (Value.unit,h) := by
    rw [free,access_hit (Heap.get_put ..)]
    simp [Heap.put_same clear]
  rw [fill,seq_assoc,seq_single _ wr,seq_single _ (read_hit (Heap.get_put ..) _ a)]
  change (free (Value.loc p) ;; constVal (reply (Value.loc p) w)) (w,h.put p (some w)) a z ↔ _
  rw [seq_single _ fr]; rfl

theorem eval (init w : Value Loc) (reply : Value Loc → Value Loc → Value Loc) (x : Row Loc)
    (a : Allocator Loc) (z) :
    run init w reply x a z ↔ ∃ p, a.offers x.2 p ∧ z = some (reply (Value.loc p) w,x.2) := by
  unfold run seq extend
  rw [show ∀ (m : Collect Loc) (k : Comp Loc), (m >>= k) a = (m a >>= fun t => k t a)
        from fun _ _ => rfl, Outcome.bind_mem]
  constructor
  · rintro (⟨_,_,_,e⟩ | ⟨y,⟨p,hp,e⟩,t⟩)
    · contradiction
    · cases Option.some.inj e
      exact ⟨p,hp,(fill_eval p _ (a.clear hp) init w reply a z).mp t⟩
  · rintro ⟨p,hp,e⟩
    refine .inr ⟨_,⟨p,hp,rfl⟩,?_⟩
    exact (fill_eval p _ (a.clear hp) init w reply a z).mpr e

theorem hidden_eval (init w : Value Loc) (g : Value Loc → Value Loc) (x : Row Loc) (a : Allocator Loc) (z) :
    run init w (fun _ u => g u) x a z ↔ z = some (g w,x.2) := by
  rw [eval]
  obtain ⟨p,hp⟩ := a.ready x.2
  exact ⟨by rintro ⟨_,_,e⟩; exact e,fun e => ⟨p,hp,e⟩⟩

end Scratch
end
end CSL
