import CSL.Snapshot
import CSL.Peers

/-! Fixed-precondition equivalence is too weak. Unrestricted contract
equivalence is still too weak for clients with no public cut. -/
namespace CSL
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

namespace Peers

theorem retain_separates {p q : Loc} (ne : p ≠ q) :
    ∃ M, Triple (handles p q) (fromInput fun x => [heap| (x,Free (!x))]) M ∧
      ¬ Triple (handles p q) (fromInput fun x => [heap| (x,Free x)]) M := by
  have bridge (lib : Var → Expr Loc) :
      fromInput (fun x => [heap| (x,{lib x})]) ;; fromInput (fun z => [heap| Fst z]) =
        fromInput (fun x => [heap| {lib x} ;; x]) := project_after_pair true lib
  have t := retained ne
  rw [← bridge (fun x => [heap| Free (!x)])] at t
  obtain ⟨M,u,v⟩ := t.cut_of_blind (project_blind true)
  refine ⟨M,u,fun h => ?_⟩
  have bad := h.bind v
  rw [bridge (fun x => [heap| Free x])] at bad
  exact (clients_differ ne).2 (((cleanup_iff _ _).mpr bad).weaken (fun _ _ => trivial))

private theorem remember {p q m : Loc} {f : Var → Expr Loc} {out : Row Loc}
    (mp : m ≠ p) (mq : m ≠ q) (e : ∀ a z, fromInput f (entry p q) a z ↔ z = some out) :
    Triple (AtRow (attach (entry p q) (Heap.cell m (.loc p)))) (fromInput f)
      (AtRow (attach out (Heap.cell m (.loc p)))) := by
  have sep : (entry p q).2.disj (Heap.cell m (.loc p)) :=
    ((Heap.disj_join ..).mpr ⟨cell_disjoint mp _ _,cell_disjoint mq _ _⟩).symm
  apply Triple.point
  intro a z
  have sim := (fromInput_prog f).simulates a _ _ sep
    (by rw [e]; simp)
  constructor
  · intro h
    obtain ⟨y,v,rfl⟩ := sim.2 h
    cases Option.some.inj ((e ..).mp v)
    rfl
  · rintro rfl; exact (sim.1 ((e ..).mpr rfl)).2

/-- An ordinary, readable contract on two marked inputs distinguishes
the implementations. The library never receives the witness pointer. -/
theorem marked_handles {p q m : Loc} (ne : p ≠ q) (mp : m ≠ p) (mq : m ≠ q) :
    let P := Plus (AtRow (attach (entry p q) (Heap.cell m (.loc p))))
      (AtRow (attach (entry q p) (Heap.cell m (.loc q))))
    let Q := Upper (UnitAtom fun h =>
      ∃ v w, hsep (pt v w) (pt (.loc m) v) h)
    Triple P (fromInput fun x => [heap| Free (!x)]) Q ∧
      ¬ Triple P (fromInput fun x => [heap| Free x]) Q := by
  intro P Q
  constructor
  · apply ((remember (f := fun x => [heap| Free (!x)]) mp mq (drop_peer ne)).plus
      (remember mq mp (drop_peer ne.symm))).weaken
    rw [plus_rows]
    intro s t
    apply upper_atom.mpr
    intro y h
    rcases (t y).mp h with eq | eq <;> have e : y = _ := eq <;> subst y
    · exact ⟨rfl,.loc p,.loc q,_,_,cell_disjoint mp.symm _ _,rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩
    · exact ⟨rfl,.loc q,.loc p,_,_,cell_disjoint mq.symm _ _,rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩
  · intro t
    have u := (remember (f := fun x => [heap| Free x]) mp mq (drop_handle ne)).plus
      (remember mq mp (drop_handle ne.symm))
    unfold P at t
    rw [plus_rows] at t
    rw [plus_rows,plus_rows] at u
    let r := (Group.one (attach (entry p q) (Heap.cell m (.loc p)))).union
      (Group.one (attach (entry q p) (Heap.cell m (.loc q))))
    obtain ⟨s,_,hs,b⟩ := (u.both t).run (spread_sees r) (fun _ => Iff.rfl)
    let out := attach (.unit,Heap.cell q (.loc p)) (Heap.cell m (.loc p))
    obtain ⟨_,v,w,l,r,d,e,hv,hm⟩ := upper_atom.mp b ((hs out).mpr (.inl rfl))
    rw [pt_loc] at hm
    subst r
    change (Heap.cell q (.loc p)).join (Heap.cell m (.loc p)) = l.join (Heap.cell m v) at e
    have eq := congrArg (fun h => h.get m) e
    rw [Heap.join_comm (cell_disjoint mq.symm _ _),Heap.join_comm d] at eq
    simp only [Heap.join_owned (Heap.get_cell ..),Option.some.injEq] at eq
    subst v
    rw [pt_loc] at hv
    subst l
    have miss : ((Heap.cell q (.loc p)).join (Heap.cell m (.loc p))).get p = none :=
      (Heap.join_none ..).mpr ⟨Heap.get_other _ _ ne,Heap.get_other _ _ mp.symm⟩
    rw [e,Heap.join_owned (Heap.get_cell ..)] at miss
    contradiction

end Peers

namespace Requery

private theorem unary (i : Bool) :
    fromInput (Loc := Loc) (fun _ => [heap| {probe} = {bool (!i)}]) = query i := by
  rfl

/-- Even an explicit pair cannot show which allocator produced a bit. -/
theorem paired_same_theory (P Q : Ctx Loc) (i j : Bool) :
    Triple P (fromInput fun x => [heap| (x,{probe} = {bool (!i)})]) Q ↔
    Triple P (fromInput fun x => [heap| (x,{probe} = {bool (!j)})]) Q := by
  have transfer (u v : Bool) := (pair_theory (Loc := Loc)
    (fun _ => [heap| {probe} = {bool (!u)}]) (fun _ => [heap| {probe} = {bool (!v)}])).mp
    (by rw [unary,unary]; exact fun P Q => (same_theory P Q u v).mp) P Q
  exact ⟨transfer i j,transfer j i⟩

/-- The old comparison still works, now at a cut that retains the input.
Even for one initial row this valid client has no such public cut. -/
theorem no_paired_cut (x : Row Loc) :
    let f := fromInput fun w => [heap| (w,{probe} = #true)]
    let d := fromInput fun z => invoke (fun y => [heap| {probe} = y]) [heap| Snd z]
    Triple (AtRow x) (f ;; d) (agrees x.2) ∧
      ¬ HasCut (AtRow x) f d (agrees x.2) := by
  intro f d
  have forget (i : Bool) :
      fromInput (Loc := Loc) (fun w => [heap| (w,{probe} = {bool (!i)})]) ;; d =
        query i ;; compareAgain := by
    unfold d
    rw [fromInput_invoke,← seq_assoc]
    have eq := project_after_pair (Loc := Loc) false (fun _ => [heap| {probe} = {bool (!i)}])
    change _ = fromInput (fun _ => [heap| {probe} = {bool (!i)}]) at eq
    rw [eq,unary]
    rfl
  constructor
  · have t := client x
    rw [← forget false] at t
    exact t
  · rintro ⟨M,t,u⟩
    apply switched_fails x
    rw [← forget true]
    exact ((paired_same_theory _ _ false true).mp t).bind u

end Requery
end
end CSL
