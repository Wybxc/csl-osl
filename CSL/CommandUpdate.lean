import CSL.CommandLocal

/-! A store combines a read-only calculation on the original heap with
a single-cell update. The two heap assertions below are formulas of
ordinary separation logic. Neither carries an environment of temporaries. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {d e : Expr Loc}
  {h g : Heap Loc} {p u w : Value Loc} {F : HProp Loc}
  {P Q : HCtx Loc} {a : Allocator Loc}

theorem replace_cell (q : Loc) :
    hsep (pt (.loc q) u) (wand (pt (.loc q) w) F) h ↔
      h.get q = some u ∧ F (h.put q (some w)) := by
  have join (f : Heap Loc) (free : f.get q = none) :
      f.disj (Heap.cell q w) ∧ f.join (Heap.cell q w) = f.put q (some w) := by
    have d : (Heap.cell q w).disj f := (Heap.emp_disj f).put free _
    refine ⟨d.symm,?_⟩
    rw [Heap.join_comm d.symm]
    simpa [Heap.cell] using (Heap.put_join (h := Heap.emp) free (some w)).symm
  rw [cell_split]
  constructor
  · rintro ⟨f,b,k,rfl⟩
    obtain ⟨t,l⟩ := join f b
    exact ⟨Heap.get_put ..,by simpa only [Heap.put_put,l] using k _ t (by simp)⟩
  · rintro ⟨m,k⟩
    refine ⟨h.put q none,Heap.get_put ..,?_,by rw [Heap.put_put,Heap.put_same m]⟩
    intro b _ t
    rw [pt_loc] at t
    subst b
    rwa [(join _ (Heap.get_put ..)).2,Heap.put_put]

/-- Both operands refer to the entire old heap before it is split. -/
def storePre (d e : Expr Loc) (F : HProp Loc) : HProp Loc := fun h =>
  ∃ p u w, d h = some p ∧ e h = some w ∧ hsep (pt p u) (wand (pt p w) F) h

/-- Restore the old cell before testing the input assertion and operands. -/
def storePost (d e : Expr Loc) (F : HProp Loc) : HProp Loc := fun g =>
  ∃ p u w, hsep (pt p w)
    (wand (pt p u) (fun h => F h ∧ d h = some p ∧ e h = some w)) g

theorem store_exit (a : Allocator Loc) :
    store d e h a (some g) ↔ ∃ q u w, d h = some (.loc q) ∧ h.get q = some u ∧
      e h = some w ∧ g = h.put q (some w) := by
  cases l : d h with
  | none => simp [store,slot,l]
  | some v =>
    cases v with
    | loc q =>
      cases k : h.get q <;> cases m : e h <;> simp [store,slot,l,k,m]
    | _ => cases m : e h <;> simp [store,slot,l,m]

theorem storePre_iff (a : Allocator Loc) :
    storePre d e F h ↔ ∃ g, store d e h a (some g) ∧ F g := by
  constructor
  · rintro ⟨p,u,w,r,t,m⟩
    have valid : ∃ q, p = .loc q := by
      obtain ⟨_,_,_,_,k,_⟩ := m
      exact pt_address k
    obtain ⟨q,rfl⟩ := valid
    obtain ⟨b,j⟩ := (replace_cell q).mp m
    exact ⟨_,(store_exit a).mpr ⟨q,u,w,r,b,t,rfl⟩,j⟩
  · rintro ⟨g,l,v⟩
    obtain ⟨q,u,w,r,b,t,rfl⟩ := (store_exit a).mp l
    exact ⟨_,u,w,r,t,(replace_cell q).mpr ⟨b,v⟩⟩

theorem storePost_iff (a : Allocator Loc) :
    storePost d e F g ↔ ∃ h, F h ∧ store d e h a (some g) := by
  constructor
  · rintro ⟨p,u,w,m⟩
    have valid : ∃ q, p = .loc q := by
      obtain ⟨_,_,_,_,k,_⟩ := m
      exact pt_address k
    obtain ⟨q,rfl⟩ := valid
    obtain ⟨b,v,r,t⟩ := (replace_cell q).mp m
    exact ⟨_,v,(store_exit a).mpr
      ⟨q,u,w,r,Heap.get_put ..,t,by rw [Heap.put_put,Heap.put_same b]⟩⟩
  · rintro ⟨h,v,l⟩
    obtain ⟨q,u,w,r,b,t,rfl⟩ := (store_exit a).mp l
    refine ⟨.loc q,u,w,(replace_cell q).mpr ⟨Heap.get_put ..,?_⟩⟩
    rw [Heap.put_put,Heap.put_same b]
    exact ⟨v,r,t⟩

private theorem store_safe (a : Allocator Loc) :
    (¬ store d e h a none) ↔ storePre d e (fun _ => True) h := by
  rw [storePre_iff a]
  have aux (o : Option (Heap Loc)) : (¬ none = o) ↔ ∃ g, some g = o ∧ True := by
    cases o <;> simp
  exact aux _

/-- Projecting a store loses no exits because both operands read the same
heap and neither uses the policy. Keep the actual policy on each source. -/
private theorem store_image {X : Collect Loc (Heap Loc)} {r s : Group (Heap Loc)}
    (m : Sees X r) (y : Sees (extend (store d e) X) s) :
    Atom (storePost d e r.has) s := by
  intro g
  rw [exit_iff y,storePost_iff .allFree]
  constructor
  · rintro ⟨a,h,t,u⟩
    exact ⟨h,seen m t,u⟩
  · rintro ⟨h,t,u⟩
    obtain ⟨a,b⟩ := origin m t
    exact ⟨a,h,b,u⟩

/-- Full context rule. The safety obligation rules out a fault hidden
by the image of the other inputs. Q may relate all the resulting heaps. -/
theorem store_iff :
    Triple P (store d e) Q ↔
      (P ⊢ᶜ Upper (Atom (storePre d e (fun _ => True)))) ∧
      ∀ r s, P r → Atom (storePost d e r.has) s → Q s := by
  constructor
  · intro t
    constructor
    · intro r p
      have m := spread_sees (Loc := Loc) r
      obtain ⟨_,y,_⟩ := t.run m p
      apply upper_atom.mpr
      intro h u
      obtain ⟨a,l⟩ := origin m u
      exact (store_safe a).mp (step_safe y l)
    · intro r s p b
      have m := spread_sees (Loc := Loc) r
      obtain ⟨u,y,q⟩ := t.run m p
      have eq : u = s := Group.ext fun h => ((store_image m y) h).trans (b h).symm
      exact eq ▸ q
  · rintro ⟨safe,post⟩ X ⟨r,m,p⟩
    have ok := upper_atom.mp (safe p)
    obtain ⟨h,t⟩ := r.live
    obtain ⟨g,w,_⟩ := (storePre_iff .allFree).mp (ok t)
    let s : Group (Heap Loc) :=
      ⟨storePost d e r.has,g,(storePost_iff .allFree).mpr ⟨h,t,w⟩⟩
    refine ⟨s,sees_extend m ?_ ?_,post r s p (fun _ => Iff.rfl)⟩
    · exact fun a _ u => (store_safe a).mpr (ok (seen m u))
    · intro v
      change storePost _ _ _ v ↔ _
      rw [storePost_iff .allFree]
      constructor
      · rintro ⟨l,b,j⟩
        obtain ⟨a,n⟩ := origin m b
        exact ⟨a,l,n,j⟩
      · rintro ⟨a,l,b,j⟩
        exact ⟨l,seen m b,j⟩

theorem store_atom (safe : ∀ ⦃h⦄, F h → storePre d e (fun _ => True) h) :
    Triple (Atom F) (store d e) (Atom (storePost d e F)) := by
  apply store_iff.mpr
  refine ⟨fun _ b => upper_atom.mpr (fun h m => safe ((b h).mp m)),?_⟩
  intro r s b k
  rwa [show F = r.has from funext (fun h => propext (b h).symm)]

theorem store_upper_iff :
    Triple P (store d e) (Upper (Atom F)) ↔ P ⊢ᶜ Upper (Atom (storePre d e F)) := by
  constructor
  · intro t r p
    obtain ⟨s,y,q⟩ := t.run (spread_sees r) p
    apply upper_atom.mpr
    intro h u
    have source : spread r (.allFree : Allocator Loc) (some h) := ⟨h,u,rfl⟩
    have ok := (store_safe .allFree).mp (step_safe y source)
    obtain ⟨g,w,_⟩ := (storePre_iff .allFree).mp ok
    exact (storePre_iff .allFree).mpr
      ⟨g,w,upper_atom.mp q ((exit_iff y g).mpr ⟨.allFree,h,source,w⟩)⟩
  · intro t
    apply store_iff.mpr
    constructor
    · intro r p
      apply upper_atom.mpr
      intro h u
      obtain ⟨g,w,_⟩ := (storePre_iff .allFree).mp (upper_atom.mp (t p) u)
      exact (storePre_iff .allFree).mpr ⟨g,w,trivial⟩
    · intro r s p b
      apply upper_atom.mpr
      intro g i
      obtain ⟨h,u,v⟩ := (storePost_iff .allFree).mp ((b g).mp i)
      obtain ⟨l,w,j⟩ := (storePre_iff .allFree).mp (upper_atom.mp (t p) u)
      exact Option.some.inj (Eq.trans w (Eq.symm v)) ▸ j

theorem lower_upper_atom {r : Group (Heap Loc)} :
    Lower (Upper (Atom F)) r ↔ ∃ h, r.has h ∧ F h := by
  constructor
  · rintro ⟨s,i,u⟩
    obtain ⟨h,t⟩ := s.live
    exact ⟨h,i t,upper_atom.mp u t⟩
  · rintro ⟨h,t,u⟩
    exact ⟨Group.one h,by rintro _ rfl; exact t,upper_atom.mpr (by rintro _ rfl; exact u)⟩

theorem store_hit_iff :
    Triple P (store d e) (Lower (Upper (Atom F))) ↔
      (P ⊢ᶜ Upper (Atom (storePre d e (fun _ => True)))) ∧
      (P ⊢ᶜ Lower (Upper (Atom (storePre d e F)))) := by
  constructor
  · intro t
    refine ⟨(store_iff.mp t).1,?_⟩
    intro r p
    obtain ⟨s,y,q⟩ := t.run (spread_sees r) p
    obtain ⟨g,i,b⟩ := lower_upper_atom.mp q
    obtain ⟨h,u,v⟩ := (storePost_iff .allFree).mp ((store_image (spread_sees r) y g).mp i)
    exact lower_upper_atom.mpr ⟨h,u,(storePre_iff .allFree).mpr ⟨g,v,b⟩⟩
  · rintro ⟨ok,t⟩
    refine store_iff.mpr ⟨ok,?_⟩
    intro r s p b
    obtain ⟨h,u,l⟩ := lower_upper_atom.mp (t p)
    obtain ⟨g,w,j⟩ := (storePre_iff .allFree).mp l
    exact lower_upper_atom.mpr ⟨g,(b g).mpr ((storePost_iff .allFree).mpr ⟨h,u,w⟩),j⟩

/-- Useful when input and output differ at just one slot. The index
may describe correlated data and may be absent from the program. No
separate group progress premise is made for any one index. -/
theorem assign_indexed {I : Type} (p u w : I → Value Loc) (F : I → HProp Loc)
    (read : ∀ i ⦃h⦄, hsep (pt (p i) (u i)) (F i) h →
      d h = some (p i) ∧ e h = some (w i)) :
    Triple (Atom (fun h => ∃ i, hsep (pt (p i) (u i)) (F i) h)) (store d e)
      (Atom (fun h => ∃ i, hsep (pt (p i) (w i)) (F i) h)) := by
  have safe : ∀ ⦃h⦄, (∃ i, hsep (pt (p i) (u i)) (F i) h) →
      storePre d e (fun _ => True) h := by
    rintro h ⟨i,m⟩
    obtain ⟨a,b⟩ := read i m
    refine ⟨p i,u i,w i,a,b,?_⟩
    obtain ⟨s,t,v,rfl,k,_⟩ := m
    exact ⟨s,t,v,rfl,k,fun _ _ _ => trivial⟩
  apply (store_atom safe).weaken
  intro r m g
  rw [m,storePost_iff .allFree]
  constructor
  · rintro ⟨h,⟨i,b⟩,run⟩
    obtain ⟨addr,rhs⟩ := read i b
    obtain ⟨q,x,v,a,_,e,rfl⟩ := (store_exit _).mp run
    have eq := Option.some.inj (addr.symm.trans a)
    rw [eq] at b
    obtain ⟨t,z,y,rfl⟩ := (cell_split q).mp b
    refine ⟨i,?_⟩
    rw [eq,Option.some.inj (e.symm.trans rhs),Heap.put_put]
    exact (cell_split q).mpr ⟨t,z,y,rfl⟩
  · rintro ⟨i,b⟩
    have valid : ∃ q, p i = .loc q := by
      obtain ⟨_,_,_,_,k,_⟩ := b
      exact pt_address k
    obtain ⟨q,eq⟩ := valid
    rw [eq] at b
    obtain ⟨t,z,y,rfl⟩ := (cell_split q).mp b
    have old : hsep (pt (p i) (u i)) (F i) (t.put q (some (u i))) := by
      rw [eq]; exact (cell_split q).mpr ⟨t,z,y,rfl⟩
    obtain ⟨a,v⟩ := read i old
    exact ⟨_,⟨i,old⟩,(store_exit _).mpr
      ⟨q,u i,w i,a.trans (congrArg some eq),Heap.get_put ..,v,(Heap.put_put ..).symm⟩⟩

end
end CSL.Cmd
