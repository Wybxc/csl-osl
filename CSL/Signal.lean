import CSL.Vacancy
import CSL.Forward

/-! A forwarding test on an entire nonempty family. The caller need
only test safety, progress and vacancy of the released signal address.
The original contracts can be recovered with no bound on payload size. -/
namespace CSL
noncomputable section
open HeapLang
variable {Loc I : Type} [InfiniteLoc Loc]

/-- An upper row bound descends to a single productive input of each
actual group. Different strategies can use different normal exits. -/
theorem Triple.some_row {c : Comp Loc} {P : Ctx Loc} {φ : Value Loc → HProp Loc}
    (t : Triple P c (Upper (Atom φ))) {r : Cap Loc} (hr : P r) :
    ∃ x, r.has x ∧ Triple (AtRow x) c (Upper (Atom φ)) := by
  obtain ⟨u,v⟩ := triple_upper_atom_iff.mp t
  obtain ⟨x,m,e⟩ := v hr
  refine ⟨x,m,triple_upper_atom_iff.mpr ⟨?_,?_⟩⟩
  · intro s b y hy
    have eq : y = x := (b _).mp hy
    subst y; exact u hr m
  · intro s b
    exact ⟨x,(b _).mpr rfl,e⟩

namespace Relay
open Gate Receipt

variable {p j : Loc} {f q s : Var → Expr Loc}

private theorem payload_clear {n : Nat} {w : Value Loc} {l : Heap Loc}
    (d : (received p j n w).2.disj l) : l.get p = none :=
  (d p).resolve_left (by
    rw [show (received p j n w).2.get p = some (.bool true) from
      Heap.join_owned (Heap.get_cell ..)]
    simp)

/-- The desired final family has a hole at the original signal.
The input must be realizable: otherwise a purported payload could
initially overlap that very signal. -/
theorem result_clear [Nonempty I] (ne : p ≠ j) (a : Routes Loc I)
    (inh : ∃ r, inputs a p j r) :
    result a j ⊢ᶜ Upper (Atom fun _ h => h.get p = none) := by
  obtain ⟨r,u⟩ := inh
  obtain ⟨_,hit,part⟩ := select_positive a u
  obtain ⟨_,_,⟨_,_,pos⟩,_⟩ := cond_hit part hit
  intro v e; apply upper_atom.mpr
  intro y m
  obtain ⟨i,b,l,hl,eq⟩ := (e y).mp m
  obtain ⟨x,t,d,_,one,k⟩ := pos i
  change t = a.payload i.val at k; subst t
  have openSlot := payload_clear (d ((one _).mpr rfl) hl)
  change y = attach (after j (a.dest i.val) b) l at eq
  subst y
  exact (Heap.join_none ..).mpr ⟨Heap.get_other Heap.emp _ ne,openSlot⟩

private theorem recover_one (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (service : Service (fromInput s)) (n : Nat) (old : Value Loc) {l : Heap Loc}
    (d : (received p j n old).2.disj l)
    (test : Triple (AtRow (attach (received p j n old) l))
      (forward f q s p j) (Upper (Atom fun _ h => h.get p = none))) :
    Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp)) := by
  have legal := (Heap.disj_join ..).mp d.symm
  have vac : ((Heap.cell j old).join l).get p = none :=
    (Heap.join_none ..).mpr ⟨Heap.get_other Heap.emp _ ne,payload_clear d⟩
  have tail := (service.client j old n).frame (service.submitProg j) (· = l)
  rw [active_frame ne gate old n _ d] at test
  rw [unit_emp]
  refine recover_discard q (fun _ => rfl) vac (service.submitProg j)
    (tail.strengthen ?_) test
  intro r m
  apply resource_fixed.mpr
  refine ⟨Group.one (before j old n),fun _ => Iff.rfl,?_,?_⟩
  · rintro _ rfl; exact legal.2.symm
  · apply Group.ext; intro y
    rw [m y]
    change y = attach (before j old n) l ↔ _
    simp [Group.image,Group.one,attach]

/-- Any satisfiable refinement of the declared batch suffices. The
particular productive row is inferred, never chosen as a precondition. -/
theorem signal_iff [Nonempty I] (ne : p ≠ j) (gate : Filter p (atFlag f p))
    (service : Service (fromInput s)) (a : Routes Loc I) {P : Ctx Loc}
    (admissible : P ⊢ᶜ inputs a p j) (inh : ∃ r, P r) :
    Triple P (forward f q s p j) (Upper (Atom fun _ h => h.get p = none)) ↔
      Triple (UnitAtom emp) (fromInput q) (Upper (Atom fun _ => emp)) := by
  obtain ⟨r,u⟩ := inh
  constructor
  · intro t
    obtain ⟨x,hx,one⟩ := t.some_row u
    obtain ⟨dom,hit,selected⟩ := select_positive a (admissible u)
    have on : flagged p true x.2 := by
      have start := one
      rw [forward_code] at start
      obtain ⟨y,pass⟩ := start.reach.progress (x := x) .allFree (fun _ => Iff.rfl)
      exact ((gate.eval x (upper_atom.mp dom hx) _ _).mp pass).1
    obtain ⟨_,cut,⟨v,rfl,pos⟩,_⟩ := cond_hit selected hit
    obtain ⟨i,e⟩ := (cut x).mpr ⟨hx,on⟩
    obtain ⟨y,b,d,eq,z,_⟩ := pos i
    rw [eq] at e
    obtain ⟨w,l,m,ml,rfl⟩ := e
    have wEq : w = received p j (a.dest i.val) (a.old i.val) := (z _).mp m
    subst w
    exact recover_one ne gate service _ _ (d m ml) one
  · intro wait
    exact (forward_client ne gate wait service a).consequence admissible
      (result_clear ne a ⟨r,admissible u⟩)

end Relay
end
end CSL
