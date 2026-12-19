import CSL.Judgment
import CSL.Triple

/-! Immutable lexical coordinates in the same ReaderT and Triple.
Products here are types of endpoints in the logic. They do not add
runtime values, expression constructors or observations of identities. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {A B D E : Type}

/-- Retain the left block. The computation only receives the right
block and the current heap. No additional allocator is sampled. -/
def strength (c : Comp Loc A B) : Comp Loc (D × A) (D × B) :=
  fun x => c (x.1.2,x.2) >>= fun y => pure ((x.1.1,y.1),y.2)

theorem strength_mem (c : Comp Loc A B) (d : D) (x : Row Loc A) (a : Allocator Loc)
    (z : Option (Row Loc (D × B))) :
    strength c ((d,x.1),x.2) a z ↔
      (z = none ∧ c x a none) ∨ ∃ y, c x a (some y) ∧ z = some ((d,y.1),y.2) := Iff.rfl

@[simp] theorem strength_fault (c : Comp Loc A B) (d : D) (x : Row Loc A) (a : Allocator Loc) :
    strength c ((d,x.1),x.2) a none ↔ c x a none := by simp [strength_mem]

theorem strength_ret (f : A → B) :
    strength (ret (Loc := Loc) f) = ret (fun z : D × A => (z.1,f z.2)) := by
  funext x
  simp [strength,ret]

theorem strength_seq (c : Comp Loc A B) (k : Comp Loc B E) :
    strength (D := D) (c ;; k) = strength c ;; strength k := by
  funext x
  simp only [strength,seq,extend,bind_assoc,pure_bind]

/-- The diagonal is used only when the expression may read the
retained data. The two copies are correlated. -/
theorem let_cut (e : Comp Loc A B) (k : Comp Loc (A × B) E) :
    (fun x : Row Loc A => e x >>= fun y => k ((x.1,y.1),y.2)) =
      (ret (fun x => (x,x)) ;; strength e) ;; k := by
  funext x
  simp only [seq,extend,ret,strength,bind_assoc,pure_bind]

/-- A deterministic expression under a heap precondition. This gives
the whole graph, even for the identity and constant functions. -/
theorem Triple.let_graph {φ : A → HProp Loc} {e : Comp Loc A B}
    (f : A → B) (ev : ∀ x h, φ x h → e (x,h) = pure (f x,h)) :
    Triple (Atom φ) (CSL.ret (fun x => (x,x)) ;; strength e)
      (Atom fun z h => φ z.1 h ∧ z.2 = f z.1) := by
  apply Triple.image (fun x => ((x.1,f x.1),x.2))
  · intro r m x u a z
    have t := ev _ _ ((m x).mp u)
    simp only [seq,extend,CSL.ret,strength,pure_bind,t]
    rfl
  · intro r m z
    constructor
    · rintro ⟨x,u,rfl⟩
      exact ⟨(m x).mp u,rfl⟩
    · rintro ⟨u,w⟩
      exact ⟨(z.1.1,z.2),(m _).mpr u,Prod.ext (Prod.ext rfl w) rfl⟩

/-- Encoding the two live coordinates as a runtime pair recovers the
old unary cut exactly, including faults, at every allocator. -/
theorem HeapLang.pair_cut (e : HeapLang.Var → HeapLang.Expr Loc) :
    (ret (fun x => (x,x)) ;; strength (HeapLang.fromInput e)) ;;
      ret (fun z => Value.pair z.1 z.2) =
      HeapLang.fromInput (fun x => HeapLang.pair (HeapLang.var x) (e x)) := by
  rw [HeapLang.fromInput_pair]
  funext x
  simp only [seq,extend,ret,strength,input,bind_assoc,pure_bind]
  rfl

end
end CSL
