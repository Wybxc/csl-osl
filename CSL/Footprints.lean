import CSL.SameInput

/-! A small comparison domain for library substitution. Covering here
means only extension by a disjoint resource, not using a symmetry or
a special property of an implementation. -/
namespace CSL
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {F G : HProp Loc} {h : Heap Loc}

/-- The minimal models of an ordinary heap assertion. -/
def minimal (F : HProp Loc) : HProp Loc := fun h =>
  F h ∧ ¬ hsep F (fun u => ¬ emp u) h

/-- Every model contains a minimal model. This uses only finite support.
The supporting list need not be duplicate-free or exact. -/
theorem minimal_exists (ok : F h) : hsep (minimal F) (fun _ => True) h := by
  obtain ⟨xs,fin⟩ := h.finite
  generalize eq : xs.length = n
  induction n using Nat.strongRecOn generalizing xs h with
  | ind n ih =>
    by_cases split : hsep F (fun u => ¬ emp u) h
    · obtain ⟨l,r,d,rfl,t,ne⟩ := split
      have someCell : ∃ p, r.get p ≠ none := by
        apply Classical.byContradiction; intro absent
        exact ne (Heap.ext (fun p => Classical.byContradiction (fun u => absent ⟨p,u⟩)))
      obtain ⟨p,pr⟩ := someCell
      have pin : p ∈ xs := by
        apply Classical.byContradiction; intro no
        exact pr ((Heap.join_none ..).mp (fin p no)).2
      have drop : ∀ q, q ∉ xs.erase p → l.get q = none := by
        intro q m
        by_cases e : q = p
        · subst q; exact (d p).resolve_right pr
        · exact ((Heap.join_none ..).mp
            (fin q (fun u => m ((List.mem_erase_of_ne e).mpr u)))).1
      have lt : (xs.erase p).length < n := by
        rw [List.length_erase_of_mem pin]
        have pos := List.length_pos_of_mem pin
        omega
      obtain ⟨a,b,k,rfl,w,_⟩ := ih _ lt t _ drop rfl
      obtain ⟨u,v⟩ := (Heap.disj_join ..).mp d.symm
      exact ⟨a,b.join r,(Heap.disj_join ..).mpr ⟨k,u.symm⟩,
        Heap.join_assoc ..,w,trivial⟩
    · exact ⟨h,Heap.emp,Heap.disj_emp _,(Heap.join_emp _).symm,⟨ok,split⟩,trivial⟩

/-- Among subfamilies of F, the ones that generate every F by
extension are exactly the ones containing all the minimal models. -/
theorem minimal_cover_iff (sub : ∀ h, G h → F h) :
    (∀ h, F h → hsep G (fun _ => True) h) ↔ ∀ h, minimal F h → G h := by
  constructor
  · rintro cover h ⟨ok,small⟩
    obtain ⟨l,r,d,e,w,_⟩ := cover h ok
    have r0 : r = Heap.emp :=
      Classical.byContradiction fun ne => small ⟨l,r,d,e,sub _ w,ne⟩
    rw [e,r0,Heap.join_emp]; exact w
  · intro all h p
    obtain ⟨l,r,d,e,w,_⟩ := minimal_exists p
    exact ⟨l,r,d,e,all _ w,trivial⟩

variable {f g : Comp Loc} {φ : Value Loc → HProp Loc}

/-- Safety at all policies is preserved under every disjoint extension.
Only a legal local input is needed. -/
theorem Prog.safe_extension (t : Prog f) {x : Row Loc}
    (ok : ∀ a, ¬ f x a none) {r : Heap Loc} (d : x.2.disj r) (a : Allocator Loc) :
    ¬ f (attach x r) a none := (t.simulates a x r d (ok _)).safe

/-- Agreement extends by the very same transformation on both sides.
This includes preservation of a completely empty local outcome. -/
theorem Prog.agree_extension (t : Prog f) (u : Prog g) {x : Row Loc}
    (ok : ∀ a, ¬ f x a none) (eq : g x = f x)
    {r : Heap Loc} (d : x.2.disj r) : g (attach x r) = f (attach x r) := by
  funext a
  rw [t.local_map a x r d (ok _),u.local_map a x r d (by rw [eq]; exact ok _),eq]

/-- The least family of safe rows generating all safe rows by framing
consists of the minimal safe heaps, separately for each input value. -/
theorem footprint_cover_iff
    (safe : ∀ v h, φ v h → ∀ a, ¬ f (v,h) a none) :
    (∀ v h, (∀ a, ¬ f (v,h) a none) → hsep (φ v) (fun _ => True) h) ↔
    ∀ v h, minimal (fun l => ∀ a, ¬ f (v,l) a none) h → φ v h :=
  forall_congr' (fun v => minimal_cover_iff (safe v))

/-- Testing may use any generating family of safe heaps. In particular
a simpler overapproximation of the minimal heaps also works if safe. -/
theorem refines_on_cover (t : Prog f) (u : Prog g)
    (safe : ∀ v h, φ v h → ∀ a, ¬ f (v,h) a none)
    (cover : ∀ v h, (∀ a, ¬ f (v,h) a none) → hsep (φ v) (fun _ => True) h) :
    Refines g f ↔ ∀ v h, φ v h → g (v,h) = f (v,h) := by
  refine ⟨fun e v h p => e _ (safe v h p),?_⟩
  rintro eq ⟨v,h⟩ ok
  obtain ⟨l,r,d,rfl,p,_⟩ := cover v h ok
  exact t.agree_extension u (safe v l p) (eq v l p) d

theorem refines_on_footprints (t : Prog f) (u : Prog g) :
    Refines g f ↔ ∀ v h, minimal (fun l => ∀ a, ¬ f (v,l) a none) h → g (v,h) = f (v,h) :=
  refines_on_cover t u (fun _ _ p => p.1) (fun v _ =>
    minimal_exists (F := fun l => ∀ a, ¬ f (v,l) a none))


/-- If local outcomes have ordinary atom specifications, the reference
code need not run again in the comparison. The postconditions can describe
whole nondeterministic sets. A silent call has no such postcondition. -/
theorem refines_by_atoms {I : Type} {x : I → Row Loc} {ψ : I → Value Loc → HProp Loc}
    (t : Prog f) (u : Prog g)
    (cover : ∀ y, (∀ a, ¬ f y a none) → ∃ i r, (x i).2.disj r ∧ y = attach (x i) r)
    (spec : ∀ i, Triple (AtRow (x i)) f (Atom (ψ i))) :
    Refines g f ↔ ∀ i, Triple (AtRow (x i)) g (Atom (ψ i)) := by
  refine ⟨fun e i => e.triple (spec i),?_⟩
  intro alt y ok
  obtain ⟨i,r,d,rfl⟩ := cover y ok
  have base (a : Allocator Loc) := (spec i).test a (x i) (fun _ => Iff.rfl)
  apply t.agree_extension u _ _ d
  · intro a
    obtain ⟨_,h,_⟩ := base a
    exact h.safe
  · funext a z; apply propext
    obtain ⟨_,p,m⟩ := base a
    obtain ⟨_,q,n⟩ := (alt i).test a (x i) (fun _ => Iff.rfl)
    cases z with
    | none => exact iff_of_false q.safe p.safe
    | some w => rw [p.mem,q.mem,m w,n w]

namespace HeapLang

/-- A proposed local specification describes exactly the safe domain
after extension iff it is safe and covers every minimal heap.
The weakest precondition uses the unit alternative to allow silence. -/
theorem safe_domain_iff (t : Prog f) :
    wp (either (constVal .unit) f) (fun _ => True) =
        Upper (Atom fun v => hsep (φ v) (fun _ => True)) ↔
      (∀ v h, φ v h → ∀ a, ¬ f (v,h) a none) ∧
      (∀ v h, minimal (fun l => ∀ a, ¬ f (v,l) a none) h → φ v h) := by
  constructor
  · intro eq
    have point (v h) :
        (∀ a, ¬ f (v,h) a none) ↔ hsep (φ v) (fun _ => True) h := by
      have m := congrFun eq (Group.one (v,h))
      constructor
      · intro p
        have a := (wp_with_unit (f := f) (r := Group.one (v,h))).mpr
          (by rintro _ rfl; exact p)
        rw [m] at a
        exact upper_atom.mp a (x := (v,h)) rfl
      · intro p
        have a : Upper (Atom fun v => hsep (φ v) (fun _ => True)) (Group.one (v,h)) :=
          upper_atom.mpr (by rintro _ rfl; exact p)
        rw [← m] at a
        exact wp_with_unit.mp a _ rfl
    have safe (v h) (p : φ v h) := (point v h).mpr
      ⟨h,Heap.emp,Heap.disj_emp _,(Heap.join_emp _).symm,p,trivial⟩
    exact ⟨safe,(footprint_cover_iff safe).mp (fun v h => (point v h).mp)⟩
  · rintro ⟨safe,sub⟩
    have cover := (footprint_cover_iff safe).mpr sub
    funext r; apply propext
    rw [wp_with_unit,upper_atom]
    refine ⟨fun m x p => cover _ _ (m x p),?_⟩
    rintro m ⟨v,h⟩ p
    obtain ⟨l,w,d,e,u,_⟩ := m p
    change h = l.join w at e
    subst h
    exact t.safe_extension (x := (v,l)) (safe v l u) d

/-- For a suitable ordinary local domain a single comparison there
is equivalent to replacement in every context. The domain equation describes
all safe heaps. The comparison itself omits the extra resources. -/
theorem local_comparison (u e : Var → Expr Loc)
    (domain : wp (either (constVal .unit) (fromInput e)) (fun _ => True) =
      Upper (Atom fun v => hsep (φ v) (fun _ => True))) :
    Refines (fromInput u) (fromInput e) ↔
      Triple (Upper (Atom φ)) (fromInput fun x =>
        choose (pair (bool false) (u x)) (choose unit (pair (bool true) (e x)))) sameReplies := by
  obtain ⟨safe,sub⟩ := (safe_domain_iff (fromInput_prog _)).mp domain
  rw [compare_program,compare_on_upper (fun x => safe x.1 x.2)]
  rw [refines_on_cover (fromInput_prog _) (fromInput_prog _) safe
    ((footprint_cover_iff safe).mpr sub)]
  exact ⟨fun a x => a x.1 x.2,fun a v h => a (v,h)⟩

/-- The canonical domain always satisfies the hypothesis of local_comparison. -/
theorem minimal_safe_domain (t : Prog f) :
    wp (either (constVal .unit) f) (fun _ => True) =
      Upper (Atom fun v => hsep (minimal (fun l => ∀ a, ¬ f (v,l) a none)) (fun _ => True)) :=
  (safe_domain_iff t).mpr ⟨fun _ _ p => p.1,fun _ _ p => p⟩

end HeapLang

end
end CSL
