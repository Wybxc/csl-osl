import CSL.Command

/-! Rules for assignments and the ordinary separating conjunction.
The input and output of every triple are assertions on heap groups. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {F G K : HProp Loc}

theorem hsep_emp (G : HProp Loc) : hsep G emp = G := by
  funext h
  apply propext
  constructor
  · rintro ⟨l,g,_,rfl,m,e⟩
    change g = Heap.emp at e
    simpa [e] using m
  · exact fun m => ⟨h,Heap.emp,Heap.disj_emp _,(Heap.join_emp h).symm,m,rfl⟩

theorem hsep_comm (F G : HProp Loc) : hsep F G = hsep G F := by
  funext h
  apply propext
  constructor <;> rintro ⟨x,y,d,rfl,a,b⟩ <;>
    exact ⟨y,x,d.symm,Heap.join_comm d,b,a⟩

theorem hsep_assoc (F G K : HProp Loc) : hsep (hsep F G) K = hsep F (hsep G K) := by
  funext h
  apply propext
  constructor
  · rintro ⟨_,z,d,rfl,⟨x,y,u,rfl,a,b⟩,c⟩
    obtain ⟨v,w⟩ := (Heap.disj_join ..).mp d.symm
    exact ⟨x,_,(Heap.disj_join ..).mpr ⟨u,v.symm⟩,Heap.join_assoc ..,a,
      y,z,w.symm,rfl,b,c⟩
  · rintro ⟨x,_,d,rfl,a,⟨y,z,u,rfl,b,c⟩⟩
    obtain ⟨v,w⟩ := (Heap.disj_join ..).mp d
    exact ⟨_,z,((Heap.disj_join ..).mpr ⟨w.symm,u.symm⟩).symm,
      (Heap.join_assoc ..).symm,⟨x,y,v,rfl,a,b⟩,c⟩

theorem hsep_swap (F G K : HProp Loc) : hsep F (hsep G K) = hsep G (hsep F K) := by
  rw [← hsep_assoc,hsep_comm F G,hsep_assoc]

theorem hsep_exists {I : Type} (F : HProp Loc) (G : I → HProp Loc) :
    hsep F (fun h => ∃ i, G i h) = fun h => ∃ i, hsep F (G i) h := by
  funext h
  apply propext
  constructor
  · rintro ⟨a,b,d,rfl,m,i,t⟩
    exact ⟨i,a,b,d,rfl,m,t⟩
  · rintro ⟨i,a,b,d,rfl,m,t⟩
    exact ⟨a,b,d,rfl,m,i,t⟩

namespace Cmd
variable {p w old : Value Loc} {h : Heap Loc} {e : Expr Loc}

/-- An exact heap description is not the upper bound of that description. -/
theorem upper_atom {r : Group (Heap Loc)} :
    Upper (Atom F) r ↔ ∀ ⦃h⦄, r.has h → F h := by
  constructor
  · rintro ⟨s,l,b⟩ x m
    exact (b x).mp (l m)
  · intro t
    obtain ⟨x,m⟩ := r.live
    exact ⟨⟨F,x,t m⟩,fun _ a => t a,fun _ => Iff.rfl⟩

theorem atom_one (h : Heap Loc) (r : Group (Heap Loc)) :
    Atom (fun g => g = h) r ↔ r = Group.one h :=
  ⟨fun m => Group.ext m,by rintro rfl; exact fun _ => Iff.rfl⟩

theorem load_cell (m : hsep (pt p w) F h) : load (val p) h = some w := by
  obtain ⟨l,f,_,rfl,⟨q,rfl,rfl⟩,_⟩ := m
  exact Heap.join_owned (Heap.get_cell q w)

theorem cell_split (q : Loc) :
    hsep (pt (.loc q) w) F h ↔
      ∃ f, f.get q = none ∧ F f ∧ h = f.put q (some w) := by
  rw [pt_loc]
  constructor
  · rintro ⟨_,f,d,rfl,rfl,b⟩
    have u := (d q).resolve_left (by simp)
    exact ⟨f,u,b,by simpa [Heap.cell] using (Heap.put_join (h := Heap.emp) u (some w)).symm⟩
  · rintro ⟨f,u,b,rfl⟩
    exact ⟨Heap.cell q w,f,(Heap.emp_disj f).put u _,by
      simpa [Heap.cell] using Heap.put_join (h := Heap.emp) u (some w),rfl,b⟩

theorem cell_intro {p : Loc} {w : Value Loc} {h : Heap Loc} {G : HProp Loc}
    (fresh : h.get p = none) (rest : G h) :
    hsep (pt (.loc p) w) G (h.put p (some w)) := (cell_split p).mpr ⟨_,fresh,rest,rfl⟩

theorem slot_val (q : Loc) (m : h.get q = some w) : slot (val (.loc q)) h = some q := by
  simp [slot,val,m]

/-- Right-hand sides may read the destination. The same frame heaps
occur before and after, which is needed for the exact conclusion. -/
theorem assign (F : HProp Loc) (p old w : Value Loc) {e : Expr Loc}
    (eval : ∀ ⦃h⦄, hsep (pt p old) F h → e h = some w) :
    Triple (Atom (hsep (pt p old) F)) (store (val p) e) (Atom (hsep (pt p w) F)) := by
  by_cases a : ∃ q, p = .loc q
  · obtain ⟨q,rfl⟩ := a
    apply Triple.image (fun h => h.put q (some w))
    · intro r b h m _ _
      have u := (b h).mp m
      have v : h.get q = some old := load_cell u
      simp [store,eval u,slot_val q v]
    · intro r b h
      rw [cell_split]
      constructor
      · rintro ⟨x,m,rfl⟩
        obtain ⟨f,u,t,rfl⟩ := (cell_split q).mp ((b x).mp m)
        exact ⟨f,u,t,Heap.put_put ..⟩
      · rintro ⟨f,u,t,rfl⟩
        exact ⟨f.put q (some old),(b _).mpr ((cell_split q).mpr ⟨f,u,t,rfl⟩),
          (Heap.put_put ..).symm⟩
  · rintro X ⟨r,_,b⟩
    obtain ⟨h,m⟩ := r.live
    obtain ⟨_,_,_,_,g,_⟩ := (b h).mp m
    exact (a (pt_address g)).elim


/-- Totality on each admitted heap is sufficient for this upper bound.
The general Triple still asks for progress of the whole group. -/
theorem each {c : Cmd Loc}
    (step : ∀ h, F h → ∀ a, (¬ c h a none) ∧ (∃ g, c h a (some g)) ∧
      ∀ g, c h a (some g) → G g) : Triple (Upper (Atom F)) c (Upper (Atom G)) := by
  rintro X ⟨r,m,b⟩
  have ok := upper_atom.mp b
  let out (g : Heap Loc) := ∃ a h, X a (some h) ∧ c h a (some g)
  have live : ∃ g, out g := by
    obtain ⟨h,t⟩ := r.live
    obtain ⟨a,l⟩ := origin m t
    obtain ⟨g,w⟩ := (step h (ok t) a).2.1
    exact ⟨g,a,h,l,w⟩
  refine ⟨⟨out,live⟩,sees_extend m (fun a h l => (step h (ok (seen m l)) a).1)
    (fun _ => Iff.rfl),upper_atom.mpr ?_⟩
  rintro _ ⟨a,h,l,w⟩
  exact (step h (ok (seen m l)) a).2.2 _ w

/-- The initializer is read in the original heap. The new pointer
occupies the designated slot and the new cell holds the saved value. -/
theorem allocate (p old w : Value Loc) (F : HProp Loc)
    (eval : ∀ ⦃h⦄, hsep (pt p old) F h → e h = some w) :
    Triple (Upper (Atom (hsep (pt p old) F))) (alloc (val p) e)
      (Upper (Atom (fun h => ∃ v, hsep (pt p v) (hsep (pt v w) F) h))) := by
  apply each
  intro h m a
  have ev := eval m
  have valid : ∃ q, p = .loc q := by
    obtain ⟨_,_,_,_,b,_⟩ := m
    exact pt_address b
  obtain ⟨q,rfl⟩ := valid
  obtain ⟨f,u,g,rfl⟩ := (cell_split q).mp m
  simp only [alloc,ev,slot_val q (Heap.get_put ..)]
  obtain ⟨b,j⟩ := a.ready (f.put q (some old))
  refine ⟨by rintro ⟨_,_,d⟩; contradiction,⟨_,b,j,rfl⟩,?_⟩
  rintro _ ⟨l,d,eq⟩
  cases Option.some.inj eq
  have clear := a.clear d
  have ne : l ≠ q := by rintro rfl; simp at clear
  rw [Heap.get_other _ _ ne] at clear
  refine ⟨.loc l,(cell_split q).mpr ⟨f.put l (some w),(Heap.get_other _ _ ne.symm).trans u,
    (cell_split l).mpr ⟨f,clear,g,rfl⟩,?_⟩⟩
  ext r
  by_cases v : r = q
  · subst r; simp
  rw [Heap.get_other _ _ v,Heap.get_other _ _ v]
  by_cases t : r = l
  · subst r; simp
  rw [Heap.get_other _ _ t,Heap.get_other _ _ t,Heap.get_other _ _ v]

end Cmd
end
end CSL
