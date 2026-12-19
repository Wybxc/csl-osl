import CSL.Primitives

/-! A temporary buffer is allocated, filled, read, then released. The caller
chooses the public reply function. An address can be data even after release.
The contract proof uses cell triples. The separate execution equation is for
checking counterexamples where the allocator matters. -/
namespace CSL
noncomputable section
variable {V : Type} [Space V] {x y : Row V} {a : Allocator V} {c k : Comp V}
  {P Q : Ctx V}

theorem seq_single (k : Comp V) (e : ∀ z, c x a z ↔ z = some y) (z) :
    (c ;; k) x a z ↔ k y a z := by
  change (c x a >>= fun w => k w a) z ↔ _
  simp only [Outcome.bind_mem,e,reduceCtorEq,and_false,false_or,Option.some.injEq,exists_eq_left]

namespace Scratch
def finish (p : V) (reply : V → V → V) : Comp V :=
  input fun w => free p ;; constVal (reply p w)
def fill (p : V) (w : V) (reply : V → V → V) : Comp V :=
  write p w ;; read p ;; finish p reply
def run (init w : V) (reply : V → V → V) : Comp V :=
  alloc init ;; input (fun p => fill p w reply)

theorem program (init w : V) (reply : V → V → V) : Prog (run init w reply) :=
  .seq (.alloc _) (.input fun _ => .seq (.seq (.write _ _) (.read _))
    (.input fun _ => .seq (.free _) (.constVal _)))

theorem fill_cell (p init w : V) (reply : V → V → V) :
    Triple (Atom (fun u h => u = p ∧ pt p init h)) (fill p w reply)
      (AtRow (reply p w,Heap.emp)) := by
  apply ((Triple.write p init w p).bind (Triple.read p w Space.unit)).bind
  unfold finish
  apply Triple.inputAt (v := w)
  · apply (Triple.free p w w).bind
    rw [unit_emp]; exact Triple.const _ _
  · intro r m; apply upper_atom.mpr
    intro x h; exact ((m x).mp h).1

theorem contract (v init w : V) (reply : V → V → V) {q : V → HProp V}
    (post : ∀ p : Loc V, q (reply p.val w) Heap.emp) :
    Triple (AtRow (v,Heap.emp)) (run init w reply) (Upper (Atom q)) := by
  apply Triple.withCell
  intro p; apply Triple.of_pt; rintro a rfl
  have t := fill_cell a.val init w reply
  rw [atom_cell] at t
  exact t.eachOut (post a)

theorem hidden (v init w : V) (g : V → V) :
    Triple (AtRow (v,Heap.emp)) (run init w (fun _ u => g u)) (AtRow (g w,Heap.emp)) :=
  (contract v init w (fun _ u => g u) (q := fun v h => (v,h) = (g w,Heap.emp))
    (fun _ => rfl)).only (fun _ e => e)

theorem fill_eval (p : Loc V) (h : Heap V) (clear : h.get p = none)
    (init w : V) (reply : V → V → V) (a : Allocator V) (z) :
    fill p.val w reply (p.val,h.put p (some init)) a z ↔ z = some (reply p.val w,h) := by
  have wr (t) : write p.val w (p.val,h.put p (some init)) a t ↔
      t = some (Space.unit,h.put p (some w)) := by
    rw [write,access_hit (Heap.get_put ..)]
    simp
  have fr (t) : free p.val (w,h.put p (some w)) a t ↔ t = some (Space.unit,h) := by
    rw [free,access_hit (Heap.get_put ..)]
    simp [Heap.put_same clear]
  rw [fill,seq_assoc,seq_single _ wr,seq_single _ (read_hit (Heap.get_put ..) _ a)]
  change (free p.val ;; constVal (reply p.val w)) (w,h.put p (some w)) a z ↔ _
  rw [seq_single _ fr]; rfl

theorem eval (init w : V) (reply : V → V → V) (x : Row V)
    (a : Allocator V) (z) :
    run init w reply x a z ↔ ∃ p, a.offers x.2 p ∧ z = some (reply p.val w,x.2) := by
  unfold run seq extend
  rw [show ∀ (m : Collect V) (k : Comp V), (m >>= k) a = (m a >>= fun t => k t a)
        from fun _ _ => rfl, Outcome.bind_mem]
  constructor
  · rintro (⟨_,_,_,e⟩ | ⟨y,⟨p,hp,e⟩,t⟩)
    · contradiction
    · cases Option.some.inj e
      exact ⟨p,hp,(fill_eval p _ (a.clear hp) init w reply a z).mp t⟩
  · rintro ⟨p,hp,e⟩
    refine .inr ⟨_,⟨p,hp,rfl⟩,?_⟩
    exact (fill_eval p _ (a.clear hp) init w reply a z).mpr e

theorem hidden_eval (init w : V) (g : V → V) (x : Row V) (a : Allocator V) (z) :
    run init w (fun _ u => g u) x a z ↔ z = some (g w,x.2) := by
  rw [eval]
  obtain ⟨p,hp⟩ := a.ready x.2
  exact ⟨by rintro ⟨_,_,e⟩; exact e,fun e => ⟨p,hp,e⟩⟩

end Scratch
end
end CSL
