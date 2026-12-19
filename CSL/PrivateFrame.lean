import CSL.FiniteCover
import CSL.Primitives
import CSL.Judgment

/-! A reserved address cannot flow into the results of a public unary
expression if neither its argument nor its local data contain it.
No assumption is made on the contents of the frame. -/
namespace CSL
open HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- A condition on data, including the fields of nested pairs. -/
def Value.avoids (q : Loc) : Value Loc → Prop
  | .loc p => p ≠ q
  | .pair x y => x.avoids q ∧ y.avoids q
  | _ => True

/-- Reuse the closure proof for public programs with just one policy.
Only the data invariant is needed here. -/
private def reserve (a : Allocator Loc) (q : Loc) (w : Value Loc) : HeapLang.FiniteCover.Limit Loc where
  policy := a.down (Heap.cell q w)
  stage _ b := b = a.down (Heap.cell q w)
  earlier _ _ := id
  value := Value.avoids q
  heap h := h.get q = none ∧ ∀ p v, h.get p = some v → v.avoids q
  unit := trivial
  bool _ := trivial
  int _ := trivial
  pair _ _ := And.intro
  split _ _ := id
  get _ p v u _ := u.2 p v
  put := by
    rintro h p t ⟨d,r⟩ e b
    refine ⟨?_,?_⟩
    · exact (Heap.get_other h t (Ne.symm e)).trans d
    · intro j v m
      by_cases same : j = p
      · subst j
        rw [Heap.get_put] at m
        exact b v m
      rw [Heap.get_other h _ same] at m
      exact r j v m
  offer := by
    rintro h p ⟨d,_⟩ m
    refine ⟨?_,0,?_⟩
    · have dis : h.disj (Heap.cell q w) := ((Heap.emp_disj _).put d _).symm
      rw [a.down_offers dis] at m
      have e := ((Heap.join_none ..).mp (a.clear m)).2
      change p ≠ q
      rintro rfl
      simp at e
    · rintro _ rfl
      exact m

/-- Keep the complete functional postcondition. The extra upper bound
is established on its very same local projection. -/
theorem Triple.frame_private {k : Var → Expr Loc} {P Q : Ctx Loc}
    (t : [csl| x : P ⊢ {k x} : Q]) (q : Loc) (w : Value Loc)
    (clean : P ⊢ᶜ Upper (Atom fun v h =>
      v.avoids q ∧ ∀ p u, h.get p = some u → u.avoids q)) :
    [csl| x : Resource (pt (.loc q) w) P ⊢ {k x} :
      Resource (pt (.loc q) w) (Both Q (Upper (Atom fun v h =>
        v.avoids q ∧ ∀ p u, h.get p = some u → u.avoids q)))] := by
  rw [pt_loc]
  rintro X ⟨r,hr,s,Z,d,hp⟩
  obtain ⟨u,hu,hq⟩ := t.run (descend_sees hr d) hp
  obtain ⟨v,hv,e⟩ := frame_table (fromInput_prog k) hr d hu
  refine ⟨v,hv,u,_,e,hq,upper_atom.mpr ?_⟩
  intro y m
  obtain ⟨f,a,x,z,_,run⟩ := (part_exits hu y).mp m
  obtain ⟨dis,eq⟩ := d.legal z
  change f = Heap.cell q w at eq
  subst f
  have free := (dis q).resolve_right (by simp)
  obtain ⟨vx,hx⟩ := upper_atom.mp (clean hp) ((d.part x).mpr ⟨_,z⟩)
  have safe := (fromInput_tracks k (reserve a q w) x vx ⟨free,hx⟩ _ run).1 y rfl
  exact ⟨safe.1,safe.2.2⟩


/-- A contract at an integer request protects an unknown caller pointer,
even if the library returns a freshly allocated and retired identity. -/
theorem Triple.private_int {k : Var → Expr Loc} {i : Int}
    (t : [csl| x : (v. v = .int i ∧ emp) ⊢ {k x} : Upper (_. emp)])
    (p w : Value Loc) :
    [csl| x : (v. v = .int i ∧ p ↦ w) ⊢ {k x} : Upper (v. v ≠ p ∧ p ↦ w)] := by
  apply Triple.of_pt
  rintro q rfl
  have keep := t.frame_private q w (by
    intro r m
    apply upper_atom.mpr
    intro x e
    obtain ⟨a,b⟩ := (m x).mp e
    change x.2 = Heap.emp at b
    simp only [row,a,b]
    exact ⟨trivial,by simp⟩)
  rw [atom_emp,pt_loc] at keep
  rw [pt_loc,← resource_empty_post]
  apply (keep.strengthen (attach_empty _ _)).weaken
  rintro r ⟨s,Z,d,h,g⟩
  refine ⟨s,Z,d,upper_atom.mpr ?_⟩
  intro x e
  refine ⟨?_,upper_atom.mp h e⟩
  have good := (upper_atom.mp g e).1
  intro eq
  rw [eq] at good
  exact good rfl

end
end CSL
