import CSL.FrameTests
import CSL.HeapSyntax
import CSL.Witness

/-! The local computation can supply a cell indistinguishable from the
mark in one test. No pointer operations apart from allocation are used. -/
namespace CSL.MarkerCases
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc] {p : Loc} {s u : Cap Loc}

/-- Either leave the heap alone, or reserve one cell and drop the pointer. -/
def reserve : Expr Loc := choose [heap| #()] [heap| ref #true ;; #()]

theorem reserve_eval (x : Row Loc) (a : Allocator Loc) (z) :
    reserve.run x a z ↔ z = some (.unit,x.2) ∨
      ∃ q, a.offers x.2 q ∧ z = some (.unit,x.2.put q (some (.bool true))) := by
  rw [reserve,choose_run,either_eval,thenDo_run]
  change _ ∨ ((Raw.ref (Raw.val (.bool true))).run ;; constVal .unit) x a z ↔ _
  rw [Raw.ref_val,seq,extend_apply,Outcome.bind_mem]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨q,m,h⟩,k⟩)
    · contradiction
    cases Option.some.inj h
    exact ⟨q,m,k⟩
  · rintro ⟨q,m,k⟩
    exact .inr ⟨_,⟨q,m,rfl⟩,k⟩

theorem functional (F : HProp Loc) :
    Triple (UnitAtom F) reserve.run (Upper (UnitAtom (fun _ => True))) := by
  refine (Triple.each (p := fun v h => v = Value.unit ∧ F h) ?_).strengthen
    (fun r h => ⟨r,Group.incl_refl _,h⟩)
  intro x _ a
  simp only [reserve_eval]
  refine ⟨?_,⟨_,.inl rfl⟩,?_⟩
  · rintro (e|⟨_,_,e⟩) <;> contradiction
  · rintro _ (e|⟨_,_,e⟩) <;> cases Option.some.inj e <;> exact ⟨rfl,trivial⟩

/-- Under a policy preferring p the one-cell heap can be made from the
empty input. Under a policy preferring another address q it cannot be
made: a surviving q cell would still be present in the result. -/
private theorem no_exact (empty : s.has (.unit,Heap.emp))
    (absent : ¬ s.has (.unit,Heap.cell p (.bool true)))
    (unit : ∀ x, s.has x → x.1 = .unit) :
    ¬ Triple (Atom (Function.curry s.has)) reserve.run (Atom (Function.curry u.has)) := by
  intro t
  obtain ⟨q,out⟩ := InfiniteLoc.fresh [p]
  have ne : q ≠ p := fun e => out (by simp [e])
  have at_policy (r : Loc) (y) : u.has y ↔
      ∃ x, s.has x ∧ reserve.run x (prefer (fun _ => r)) (some y) := by
    obtain ⟨v,h,m⟩ := t.run (fixed_sees (prefer (fun _ => r)) s) (atom_has.mpr rfl)
    rw [← atom_has.mp m]
    exact fixed_exit h _
  have hit : u.has (.unit,Heap.cell p (.bool true)) := by
    refine (at_policy p _).mpr ⟨_,empty,(reserve_eval ..).mpr (.inr ⟨p,?_,rfl⟩)⟩
    exact (prefer_free rfl _).mpr rfl
  obtain ⟨x,hx,g⟩ := (at_policy q _).mp hit
  obtain ⟨v,h⟩ := x
  have e : v = .unit := unit _ hx
  subst v
  rcases (reserve_eval ..).mp g with e|⟨r,m,e⟩
  · exact absent ((Option.some.inj e).symm ▸ hx)
  · have eq : Heap.cell p (.bool true) = h.put r (some (.bool true)) :=
      congrArg Prod.snd (Option.some.inj e)
    have clear : (h.put r (some (.bool true))).get q = none := by
      rw [← eq]; exact Heap.get_other _ _ ne
    have diff : q ≠ r := by intro same; subst r; simp at clear
    rw [Heap.get_other _ _ diff] at clear
    exact diff ((prefer_free (pick := fun _ => q) clear _).mp m).symm

/-- Decompose a visible heap at p, without assuming an origin for it. -/
private theorem restore (h : Heap Loc) (p : Loc)
    (e : h.get p = some (.bool true)) :
    h = (h.put p none).join (Heap.cell p (.bool true)) := by
  have d := (Heap.emp_disj (h.put p none)).put (Heap.get_put h p none) (some (.bool true))
  rw [Heap.cell,Heap.join_comm d.symm,← Heap.put_join (Heap.get_put h p none),
    Heap.emp_join,Heap.put_put,Heap.put_same e]

private theorem with_true (hs : UnitAtom (fun h => h.get p = none) s) (y : Row Loc) :
    (tensor s (marker p true)).has y ↔
      y.1 = .unit ∧ (y.2.get p = none ∨ y.2.get p = some (.bool true)) := by
  constructor
  · rintro ⟨x,_,m,(rfl|rfl),rfl⟩
    · exact ⟨((hs x).mp m).1,.inl (by simpa [attach] using ((hs x).mp m).2)⟩
    · obtain ⟨v,n⟩ := (hs x).mp m
      refine ⟨v,.inr ?_⟩
      have d := (Heap.emp_disj x.2).put n (some (.bool true))
      rw [attach,Heap.cell,Heap.join_comm d.symm]
      exact Heap.join_owned (Heap.get_put ..)
  · rintro ⟨v,n|n⟩
    · exact ⟨y,_,(hs _).mpr ⟨v,n⟩,.inl rfl,by simp [attach]⟩
    · exact ⟨(y.1,y.2.put p none),_,(hs _).mpr ⟨v,Heap.get_put ..⟩,.inr rfl,
        Prod.ext rfl (restore y.2 p n)⟩

/-- Even testing every address with the same content can miss an extra
local cell. The one compatible product is closed under reservation. -/
theorem one_content (p q : Loc) :
    Triple (Sep (UnitAtom (fun h => h.get p = none)) (· = marker q true)) reserve.run
      (Sep (UnitAtom (fun h => h.get p = none)) (· = marker q true)) := by
  rintro X ⟨r,h,start⟩
  obtain ⟨s,T,d,e,m,g⟩ := start
  change T = marker q true at g; subst T
  have equal : q = p := by
    apply Classical.byContradiction; intro ne
    have live : s.has (.unit,Heap.cell q .unit) :=
      (m _).mpr ⟨rfl,Heap.get_other _ _ (Ne.symm ne)⟩
    have bad := d live (f := Heap.cell q (.bool true)) (.inr rfl) q
    simp at bad
  subst q; subst r
  refine ⟨_,sees_extend h ?_ ?_,s,_,d,rfl,m,rfl⟩
  · intro a x _ bad
    rcases (reserve_eval ..).mp bad with b|⟨_,_,b⟩ <;> contradiction
  · intro y
    constructor
    · intro k
      obtain ⟨a,j⟩ := origin h k
      exact ⟨a,y,j,(reserve_eval ..).mpr (.inl (congrArg some (Prod.ext ((with_true m y).mp k).1 rfl)))⟩
    · rintro ⟨a,x,u,t⟩
      have ok := ((with_true m x).mp (seen h u)).2
      apply (with_true m _).mpr
      rcases (reserve_eval ..).mp t with b | ⟨z,_,b⟩ <;> cases Option.some.inj b
      · exact ⟨rfl,ok⟩
      · refine ⟨rfl,?_⟩
        by_cases eq : p = z
        · subst z; exact .inr (Heap.get_put ..)
        · simpa only [Heap.get_other _ _ eq]

/-- With the other mark even the purely structural postcondition fails. -/
theorem other_content (p : Loc) :
    ¬ Triple (Sep (UnitAtom (fun h => h.get p = none)) (· = marker p false)) reserve.run
      (Sep (fun _ => True) (· = marker p false)) := by
  intro bad
  let S : Cap Loc := ⟨fun x => x.1 = .unit ∧ x.2.get p = none, (.unit,Heap.emp),rfl,rfl⟩
  have input : UnitAtom (fun h => h.get p = none) S := fun _ => Iff.rfl
  have test (b : Bool) : Triple (Sep (UnitAtom (fun h => h.get p = none)) (· = marker p b))
      reserve.run (Sep (fun _ => True) (· = marker p b)) := by
    cases b
    · exact bad
    · apply (one_content p p).weaken
      rintro _ ⟨v,T,d,e,_,g⟩
      exact ⟨v,T,d,e,trivial,g⟩
  obtain ⟨_,h⟩ := (functional _).atom_post_of_markers reserve.program input
    (fun _ m => m.2) test
  exact no_exact (s := S) (p := p) ⟨rfl,rfl⟩
    (by intro g; have e := g.2; simp at e) (fun _ m => m.1) h

/-- This group contains the empty heap and a heap occupying each
location, but excludes one visible result of the program. -/
def crowded (p : Loc) : Cap Loc :=
  ⟨fun x => x.1 = .unit ∧ x.2.get p ≠ some (.bool true),
    (.unit,Heap.emp),rfl,by simp⟩

theorem no_shared_vacancy (p : Loc) :
    ¬ ∃ q, ∀ x, (crowded p).has x → x.2.get q = none := by
  rintro ⟨q,h⟩
  have m : (crowded p).has (.unit,Heap.cell q .unit) := by
    refine ⟨rfl,?_⟩
    by_cases eq : p = q
    · subst q; simp
    · change (Heap.cell q .unit).get p ≠ _
      rw [Heap.cell,Heap.get_other _ _ eq]; simp
  have e := h _ m; simp at e

/-- Universal product framing can hold without a fixed visible result
if all compatible frames consist only of the empty heap. -/
theorem vacuous_framing (p : Loc) :
    (∀ R, Triple (Sep (Atom (Function.curry (crowded p).has)) R) reserve.run
      (Sep (Upper (UnitAtom (fun _ => True))) R)) ∧
    ¬ ∃ u : Cap Loc, Triple (Atom (Function.curry (crowded p).has)) reserve.run
      (Atom (Function.curry u.has)) := by
  constructor
  · apply ((functional (fun h => h.get p ≠ some (.bool true))).independent_iff_atom_post
      reserve.program).mpr
    intro s hs spare
    have e : s = crowded p := Group.ext hs
    exact (no_shared_vacancy p (e ▸ spare)).elim
  · rintro ⟨_,t⟩
    exact no_exact (s := crowded p) (p := p) ⟨rfl,by simp⟩
      (fun h => h.2 (Heap.get_cell ..)) (fun _ m => m.1) t

end
end CSL.MarkerCases
