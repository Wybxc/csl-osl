import CSL.CommandTransport
import CSL.CommandSettlementCases

/-! A single verification at two distinct ports suffices for every
instantiation of the preparation library. A separate command shows why
collapsing distinct ports is not a renaming in general. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}

namespace Permutation
variable (s : Permutation Loc) {F F' G G' : HProp Loc}

theorem pt_iff (p w : Value Loc) (h : Heap Loc) :
    pt p w h ↔ pt (s.act p) (s.act w) (s.heap h) := by
  cases p <;> simp [pt]
  rw [← s.cell,s.heap_eq]

theorem hsep_iff (left : ∀ h, F h ↔ F' (s.heap h)) (right : ∀ h, G h ↔ G' (s.heap h))
    (h : Heap Loc) : hsep F G h ↔ hsep F' G' (s.heap h) := by
  constructor
  · rintro ⟨x,y,d,rfl,m,k⟩
    exact ⟨_,_,(s.disjoint _ _).mpr d,s.join _ _,(left _).mp m,(right _).mp k⟩
  · rintro ⟨x,y,d,z,m,k⟩
    refine ⟨s.inv.heap x,s.inv.heap y,(s.inv.disjoint _ _).mpr d,?_,
      (left _).mpr (by simpa),(right _).mpr (by simpa)⟩
    apply (s.heap_eq _ _).mp
    simpa only [s.join,s.redo_heap]

theorem atom_iff (move : ∀ h, F h ↔ F' (s.heap h)) (r : Group (Heap Loc)) :
    Atom F r ↔ Atom F' (r.image s.heap) := by
  constructor
  · intro p g
    constructor
    · rintro ⟨x,m,rfl⟩
      exact (move x).mp ((p x).mp m)
    · intro m
      exact ⟨_,(p _).mpr ((move (s.inv.heap g)).mpr (by simpa)),(s.redo_heap _).symm⟩
  · intro p h
    rw [move,← p]
    exact ⟨fun m => ⟨_,m,rfl⟩,by rintro ⟨_,m,e⟩; exact (s.heap_eq _ _).mp e ▸ m⟩

theorem upper_iff (move : ∀ h, F h ↔ F' (s.heap h)) (r : Group (Heap Loc)) :
    Upper (Atom F) r ↔ Upper (Atom F') (r.image s.heap) := by
  rw [upper_atom,upper_atom]
  constructor
  · rintro b _ ⟨x,m,rfl⟩
    exact (move x).mp (b m)
  · exact fun b h m => (move h).mpr (b ⟨_,m,rfl⟩)

theorem plus {P Q A B : HCtx Loc}
    (left : ∀ u, P u ↔ A (u.image s.heap)) (right : ∀ v, Q v ↔ B (v.image s.heap))
    (r : Group (Heap Loc)) : Plus P Q r ↔ Plus A B (r.image s.heap) := by
  have split (f : Heap Loc → Heap Loc) (u v : Group (Heap Loc)) :
      (u.union v).image f = (u.image f).union (v.image f) := by
    apply Group.ext
    intro g
    constructor
    · rintro ⟨h,(x|y),t⟩
      · exact .inl ⟨h,x,t⟩
      · exact .inr ⟨h,y,t⟩
    · rintro (⟨h,x,t⟩|⟨h,y,t⟩)
      · exact ⟨h,.inl x,t⟩
      · exact ⟨h,.inr y,t⟩
  constructor
  · intro t
    obtain ⟨u,v,rfl,x,y⟩ := plus_iff.mp t
    exact plus_iff.mpr ⟨_,_,split _ _ _,(left u).mp x,(right v).mp y⟩
  · intro t
    obtain ⟨u,v,k,x,y⟩ := plus_iff.mp t
    have e := congrArg (fun z => Group.image z s.inv.heap) k
    simp only [undo_group,split] at e
    exact plus_iff.mpr ⟨_,_,e,(left _).mpr (by simpa),(right _).mpr (by simpa)⟩

end Permutation

omit [InfiniteLoc Loc] in
theorem distinct_ports {ι : Fin 2 → Loc} (different : ι 0 ≠ ι 1)
    (i j : Fin 2) : ι i = ι j ↔ i = j := by
  have two (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;>
    simp [different,Ne.symm different]

/-- All pairwise alias questions are observable at a single owned cell.
The right port need not be allocated. -/
theorem alias_test (i j : Fin n) :
    let check := fun ι : Fin n → Loc =>
      let p := Value.loc (ι i)
      let q := Value.loc (ι j)
      [cmd| *p := (p == q)]
    Source check ∧ ∀ ι, (Triple (Atom (pt (.loc (ι i)) .unit)) (check ι)
      (Atom (pt (.loc (ι i)) (.bool true))) ↔ ι i = ι j) := by
  intro check
  refine ⟨by unfold check; cmd_source,?_⟩
  intro ι
  constructor
  · intro t
    have inCell : Atom (pt (.loc (ι i)) .unit) (Group.one (Heap.cell (ι i) .unit)) := by
      rw [pt_loc,atom_one]
    apply Classical.byContradiction
    intro neq
    have out := t.force .allFree inCell (y := Heap.cell (ι i) (.bool false)) (by
      intro z
      simp [check,store,slot,equal,val,neq,Heap.cell])
    rw [pt_loc] at out
    have b := (out (Heap.cell (ι i) (.bool false))).mp rfl
    have f := congrArg (fun h => h.get (ι i)) b
    simp at f
  · intro same
    have t := assign emp (.loc (ι i)) .unit (.bool true)
      (e := equal (val (.loc (ι i))) (val (.loc (ι j)))) (by
        intro h _
        simp [equal,val,same])
    simpa only [hsep_emp] using t


namespace Settlement

/-- This is a verification of one symbolic contract, not a test on
one heap or policy. On aliased ports the required initial footprint
is impossible; the contract makes no claim about executing that case. -/
theorem verify_once {lib : (Fin 2 → Loc) → Cmd Loc} (src : Source lib)
    (ι : Fin 2 → Loc) (distinct : ι 0 ≠ ι 1)
    (proved : ∀ n, Triple (Atom (request (.loc (ι 0)) (.loc (ι 1)) n)) (lib ι)
      (Upper (Atom (ticket (.loc (ι 0)) (.loc (ι 1)) n)))) :
    ∀ κ n, Triple (Atom (request (.loc (κ 0)) (.loc (κ 1)) n)) (lib κ)
      (Upper (Atom (ticket (.loc (κ 0)) (.loc (κ 1)) n))) := by
  intro κ n
  by_cases alias : κ 0 = κ 1
  · rintro X ⟨r,_,p⟩
    obtain ⟨h,m⟩ := r.live
    have x := (p h).mp m
    simp only [request,alias,pt_loc] at x
    obtain ⟨_,_,d,_,rfl,rfl⟩ := x
    have bad := d (κ 1)
    simp at bad
  obtain ⟨s,rfl⟩ := (Permutation.ports_iff ι κ).mpr fun i j =>
    (distinct_ports distinct i j).trans (distinct_ports alias i j).symm
  refine (src.triple_iff s ι ?_ ?_).mp (proved n)
  · exact s.atom_iff (s.hsep_iff (s.pt_iff _ _) (s.pt_iff _ _))
  · apply s.upper_iff
    intro h
    have step (v : Value Loc) := s.hsep_iff (s.pt_iff (.loc (ι 0)) v)
      (s.hsep_iff (s.pt_iff v (.int n)) (s.pt_iff (.loc (ι 1)) (.int n))) h
    constructor
    · rintro ⟨v,m⟩
      exact ⟨s.act v,(step v).mp m⟩
    · rintro ⟨v,m⟩
      refine ⟨s.inv.act v,(step _).mpr ?_⟩
      simpa only [Permutation.redo,Value.mapLoc,Function.comp_apply] using m

/-- The library's two distinct slots alone do not suffice to run a
batch. The approved case demands two more, simultaneously owned. -/
theorem batch_live_iff (p a q r : Loc) (n k : Int) :
    (∃ s, Sep (Atom (request (.loc p) (.loc a) n))
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))) s) ↔ [p,a,q,r].Nodup := by
  refine ⟨?_,batch_live p a q r n k⟩
  rintro ⟨_,u,t,localGroup,decisions,cross,_⟩
  obtain ⟨yes,_,rfl,approved,_⟩ := plus_iff.mp decisions
  obtain ⟨h,m⟩ := u.live
  obtain ⟨f,kf⟩ := yes.live
  have d := cross h m f (.inl kf)
  have x := (localGroup _).mp m
  have y := (approved _).mp kf
  simp only [request,decision,pt_loc,↓reduceIte] at x y
  obtain ⟨_,_,pa,rfl,rfl,rfl⟩ := x
  obtain ⟨_,_,qr,rfl,rfl,rfl⟩ := y
  obtain ⟨dq,dr⟩ := (Heap.disj_join ..).mp d
  obtain ⟨pq,aq⟩ := (Heap.disj_join ..).mp dq.symm
  obtain ⟨pr,ar⟩ := (Heap.disj_join ..).mp dr.symm
  have diff {i j : Loc} {v w : Value Loc}
      (sep : (Heap.cell i v).disj (Heap.cell j w)) : i ≠ j := by
    rintro rfl
    have impossible := sep i
    simp at impossible
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true]
  exact ⟨⟨diff pa,diff pq.symm,diff pr.symm⟩,⟨diff aq.symm,diff ar.symm⟩,diff qr⟩

end Settlement

end
end CSL.Cmd
