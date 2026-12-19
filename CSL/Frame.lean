import CSL.Triple

/-! Keep all sources when policies coalesce. The same output table will
also support comparisons of background slices. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {c : Comp Loc}
  {X : Collect Loc} {r s u : Cap Loc} {Z : Table Loc} {F : HProp Loc}

/-- Push every legal source to the transformed allocator, including all
preimages of any shared index. No allocator has to be invertible. -/
def descend (X : Collect Loc) (Z : Table Loc) : Collect Loc := fun b z =>
  ∃ a : Allocator Loc, ∃ x f, Z x f ∧ X a (some (attach x f)) ∧ b = a.down f ∧ z = some x

theorem descend_mem (X : Collect Loc) (Z : Table Loc) (b : Allocator Loc) (x : Row Loc) :
    descend X Z b (some x) ↔
      ∃ a : Allocator Loc, ∃ f, Z x f ∧ X a (some (attach x f)) ∧ b = a.down f := by
  constructor
  · rintro ⟨a,y,f,h,u,e,v⟩
    cases Option.some.inj v
    exact ⟨a,f,h,u,e⟩
  · rintro ⟨a,f,h,u,e⟩; exact ⟨a,x,f,h,u,e,rfl⟩

theorem descend_sees (hr : Sees X r) (d : Splits F Z r s) :
    Sees (descend X Z) s := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,e⟩; contradiction
  · intro x
    rw [d.part]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨_,f,z,_,_⟩ := (descend_mem ..).mp h
      exact ⟨f,z⟩
    · rintro ⟨f,z⟩
      obtain ⟨a,h⟩ := origin hr ((d.whole _).mpr ⟨x,f,z,rfl⟩)
      exact ⟨a.down f,(descend_mem ..).mpr ⟨a,f,z,h,rfl⟩⟩

/-- The particular explanation of exits induced by the input explanation.
It is not a Cartesian product and may have several sources for one exit. -/
def exits (c : Comp Loc) (X : Collect Loc) (Z : Table Loc) : Table Loc := fun y f =>
  ∃ a : Allocator Loc, ∃ x, Z x f ∧ X a (some (attach x f)) ∧ c x (a.down f) (some y)

theorem part_exits (hu : Sees (extend c (descend X Z)) u) (y : Row Loc) :
    u.has y ↔ ∃ f, exits c X Z y f := by
  rw [exit_iff hu]
  constructor
  · rintro ⟨b,x,h,t⟩
    obtain ⟨a,f,z,hx,rfl⟩ := (descend_mem ..).mp h
    exact ⟨f,a,x,z,hx,t⟩
  · rintro ⟨f,a,x,z,hx,t⟩
    exact ⟨_,x,(descend_mem ..).mpr ⟨a,f,z,hx,rfl⟩,t⟩

theorem frame_table (hc : Prog c) (hr : Sees X r) (d : Splits F Z r s)
    (hu : Sees (extend c (descend X Z)) u) :
    ∃ t, Sees (extend c X) t ∧ Splits F (exits c X Z) t u := by
  have sim (a : Allocator Loc) (x : Row Loc) (f : Heap Loc)
      (z : Z x f) (h : X a (some (attach x f))) :=
    hc.simulates a x f (d.legal z).1
      (step_safe hu ((descend_mem ..).mpr ⟨a,f,z,h,rfl⟩))
  let whole : Row Loc → Prop := fun w => ∃ y f, exits c X Z y f ∧ w = attach y f
  have live : ∃ w, whole w := by
    obtain ⟨y,hy⟩ := u.live
    obtain ⟨f,e⟩ := (part_exits hu _).mp hy
    exact ⟨_,y,f,e,rfl⟩
  refine ⟨⟨whole,live⟩,sees_extend hr ?_ ?_,⟨?_,fun _ => Iff.rfl,part_exits hu⟩⟩
  · intro a w hw
    obtain ⟨x,f,z,rfl⟩ := (d.whole w).mp (seen hr hw)
    exact (sim a x f z hw).safe
  · intro w; constructor
    · rintro ⟨y,f,⟨a,x,z,h,t⟩,rfl⟩
      exact ⟨a,_,h,((sim a x f z h).1 t).2⟩
    · rintro ⟨a,v,h,t⟩
      obtain ⟨x,f,z,rfl⟩ := (d.whole v).mp (seen hr h)
      obtain ⟨y,hy,e⟩ := (sim a x f z h).2 t
      exact ⟨y,f,⟨a,x,z,h,hy⟩,Option.some.inj e⟩
  · rintro y f ⟨a,x,z,h,t⟩
    exact ⟨((sim a x f z h).1 t).1,(d.legal z).2⟩

/-- Ordinary Frame for every generated program, with arbitrary postcondition.
Neither closure under unions nor per-input progress is used. -/
theorem Triple.frame (t : Triple P c Q) (hc : Prog c) (F : HProp Loc) :
    Triple (Resource F P) c (Resource F Q) := by
  rintro X ⟨r,hr,s,Z,d,hp⟩
  obtain ⟨u,hu,hq⟩ := t.run (descend_sees hr d) hp
  obtain ⟨v,hv,e⟩ := frame_table hc hr d hu
  exact ⟨v,hv,u,_,e,hq⟩

theorem tensor_splits {T : Group (Heap Loc)} (d : Cross s T) :
    Splits T.has (fun x f => s.has x ∧ T.has f) (tensor s T) s := by
  refine ⟨fun _ _ h => ⟨d h.1 h.2,h.2⟩,?_,?_⟩
  · intro z; simp only [tensor, and_assoc]
  · intro x; constructor
    · intro h
      obtain ⟨f,hf⟩ := T.live
      exact ⟨f,h,hf⟩
    · rintro ⟨_,h,_⟩; exact h

/-- For an upper bound on an atom, the resource action is precisely
ordinary heap separation inside the atom. The value is unchanged. -/
theorem resource_upper_atom (F : HProp Loc) (φ : Value Loc → HProp Loc) :
    Resource F (Upper (Atom φ)) = Upper (Atom (fun v => hsep (φ v) F)) := by
  funext r; apply propext
  rw [upper_atom]
  constructor
  · rintro ⟨s,Z,d,h⟩ z hz
    obtain ⟨x,f,b,rfl⟩ := (d.whole z).mp hz
    exact ⟨x.2,f,(d.legal b).1,rfl,upper_atom.mp h ((d.part _).mpr ⟨f,b⟩),(d.legal b).2⟩
  · intro e
    let Z : Table Loc := fun x f =>
      x.2.disj f ∧ F f ∧ row φ x ∧ r.has (attach x f)
    have split (z : Row Loc) (hz : r.has z) : ∃ x f, Z x f ∧ z = attach x f := by
      obtain ⟨v,h⟩ := z
      obtain ⟨l,f,d,eq,t,b⟩ := e hz
      change h = l.join f at eq
      subst h
      exact ⟨(v,l),f,⟨d,b,t,hz⟩,rfl⟩
    obtain ⟨z,hz⟩ := r.live
    obtain ⟨x,f,b,_⟩ := split _ hz
    refine ⟨⟨fun x => ∃ f, Z x f,x,f,b⟩,Z,
      ⟨fun _ _ h => ⟨h.1,h.2.1⟩,?_,fun _ => Iff.rfl⟩,upper_atom.mpr ?_⟩
    · intro w; exact ⟨split w,by rintro ⟨_,_,a,rfl⟩; exact a.2.2.2⟩
    · rintro _ ⟨_,a⟩; exact a.2.2.1

theorem resource_emp (P : Ctx Loc) : Resource emp P = P := by
  funext r; apply propext; constructor
  · rintro ⟨s,Z,d,p⟩
    have eq : r = s := by
      apply Group.ext; intro x
      rw [d.whole,d.part]
      constructor
      · rintro ⟨y,f,b,rfl⟩
        have e : f = Heap.emp := (d.legal b).2
        simpa [attach,e] using (show ∃ g, Z y g from ⟨f,b⟩)
      · rintro ⟨f,b⟩
        have e : f = Heap.emp := (d.legal b).2
        exact ⟨x,f,b,by simp [attach,e]⟩
    exact eq.symm ▸ p
  · intro p
    refine ⟨r,fun x f => r.has x ∧ f = Heap.emp,⟨?_,?_,?_⟩,p⟩
    · rintro x _ ⟨_,rfl⟩; exact ⟨Heap.disj_emp _,rfl⟩
    · intro x; constructor
      · exact fun hx => ⟨x,_,⟨hx,rfl⟩,by simp [attach]⟩
      · rintro ⟨y,_,⟨hy,rfl⟩,rfl⟩; simpa [attach]
    · intro x; simp

theorem resource_fixed {f : Heap Loc} {r : Cap Loc} :
    Resource (fun g => g = f) P r ↔
      ∃ s, P s ∧ (∀ ⦃z⦄, s.has z → z.2.disj f) ∧ r = s.image (fun z => attach z f) := by
  constructor
  · rintro ⟨s,Z,m,p⟩
    have pairs (z) (h : s.has z) : Z z f := by
      obtain ⟨g,b⟩ := (m.part z).mp h
      have eq : g = f := (m.legal b).2
      exact eq ▸ b
    refine ⟨s,p,fun z h => (m.legal (pairs z h)).1,?_⟩
    apply Group.ext; intro w
    rw [m.whole]
    constructor
    · rintro ⟨z,g,b,rfl⟩
      have e : g = f := (m.legal b).2
      exact ⟨z,(m.part _).mpr ⟨g,b⟩,by rw [e]⟩
    · rintro ⟨z,h,rfl⟩
      exact ⟨z,_,pairs z h,rfl⟩
  · rintro ⟨s,p,d,rfl⟩
    refine ⟨s,fun z g => s.has z ∧ g = f,⟨?_,?_,?_⟩,p⟩
    · rintro _ _ ⟨h,rfl⟩; exact ⟨d h,rfl⟩
    · intro z; constructor
      · rintro ⟨x,h,rfl⟩; exact ⟨x,_,⟨h,rfl⟩,rfl⟩
      · rintro ⟨x,_,⟨h,rfl⟩,rfl⟩; exact ⟨x,h,rfl⟩
    · intro x; simp

theorem attach_empty (v : Value Loc) (f : Heap Loc) :
    AtRow (v,f) ⊢ᶜ Resource (fun g => g = f) (AtRow (v,Heap.emp)) := by
  intro r h
  apply resource_fixed.mpr
  refine ⟨Group.one _,fun _ => Iff.rfl,?_,?_⟩
  · rintro _ rfl; exact Heap.emp_disj _
  · apply Group.ext; intro z; rw [h z]; change z = (v,f) ↔ _; simp [Group.image,Group.one,attach]

/-- The same local row may belong to several contributions. Restrict all
its splits in one direction and merge the witnesses in the other. -/
theorem resource_sumOf {I : Type} [Nonempty I] (F : HProp Loc) (A : I → Ctx Loc) :
    Resource F (SumOf A) = SumOf (fun i => Resource F (A i)) := by
  funext r; apply propext
  constructor
  · rintro ⟨_,Z,d,s,rfl,p⟩
    let B (i : I) : Table Loc := fun x f => (s i).has x ∧ Z x f
    have src (i : I) (x) : (s i).has x ↔ ∃ f, B i x f := by
      constructor
      · intro hx
        obtain ⟨f,hf⟩ := (d.part x).mp ⟨i,hx⟩
        exact ⟨f,hx,hf⟩
      · rintro ⟨_,hx,_⟩; exact hx
    let t (i : I) : Cap Loc := ⟨fun w => ∃ x f, B i x f ∧ w = attach x f,by
      obtain ⟨x,hx⟩ := (s i).live
      obtain ⟨f,b⟩ := (src i x).mp hx
      exact ⟨_,x,f,b,rfl⟩⟩
    refine ⟨t,?_,fun i => ⟨s i,B i,
      ⟨fun _ _ h => d.legal h.2,fun _ => Iff.rfl,src i⟩,p i⟩⟩
    apply Group.ext; intro w; rw [d.whole]
    constructor
    · rintro ⟨x,f,b,rfl⟩
      obtain ⟨i,hx⟩ := (d.part x).mpr ⟨f,b⟩
      exact ⟨i,x,f,⟨hx,b⟩,rfl⟩
    · rintro ⟨_,x,f,⟨_,b⟩,e⟩; exact ⟨x,f,b,e⟩
  · rintro ⟨t,rfl,p⟩
    obtain ⟨s,e⟩ := Classical.axiomOfChoice (fun i => p i)
    obtain ⟨Z,d⟩ := Classical.axiomOfChoice e
    refine ⟨Group.merge s,fun x f => ∃ i, Z i x f,⟨?_,?_,?_⟩,s,rfl,fun i => (d i).2⟩
    · rintro _ _ ⟨i,b⟩; exact (d i).1.legal b
    · intro w; constructor
      · rintro ⟨i,h⟩
        obtain ⟨x,f,b,u⟩ := ((d i).1.whole w).mp h
        exact ⟨x,f,⟨i,b⟩,u⟩
      · rintro ⟨x,f,⟨i,b⟩,u⟩
        exact ⟨i,((d i).1.whole w).mpr ⟨x,f,b,u⟩⟩
    · intro x; constructor
      · rintro ⟨i,h⟩
        obtain ⟨f,b⟩ := ((d i).1.part x).mp h
        exact ⟨f,i,b⟩
      · rintro ⟨f,i,b⟩; exact ⟨i,((d i).1.part x).mpr ⟨f,b⟩⟩

theorem resource_plus (F : HProp Loc) (P Q : Ctx Loc) :
    Resource F (Plus P Q) = Plus (Resource F P) (Resource F Q) := by
  unfold Plus
  rw [resource_sumOf]
  congr 1
  funext b; cases b <;> rfl

theorem resource_fusion (F : HProp Loc) (P : Ctx Loc) :
    Resource F (Fusion P) = Fusion (Resource F P) := by
  funext r; apply propext
  constructor
  · rintro ⟨s,Z,d,J,inst,h⟩
    refine ⟨J,inst,?_⟩
    rw [← resource_sumOf F (fun _ : J => P)]
    exact ⟨s,Z,d,h⟩
  · rintro ⟨J,inst,h⟩
    rw [← resource_sumOf F (fun _ : J => P)] at h
    obtain ⟨s,Z,d,b⟩ := h
    exact ⟨s,Z,d,J,inst,b⟩

/-- The whole group may also be the first summand. This uses overlap.
It suffices that the second summand satisfies the same row bound. -/
theorem plus_upper {φ : Value Loc → HProp Loc} (h : Q ⊢ᶜ Upper (Atom φ)) :
    Plus (Upper (Atom φ)) Q = Both (Upper (Atom φ)) (Lower Q) := by
  funext r; apply propext; rw [plus_iff]
  constructor
  · rintro ⟨s,t,rfl,p,q⟩
    refine ⟨upper_atom.mpr ?_,t,fun _ e => .inr e,q⟩
    rintro _ (a|b)
    · exact upper_atom.mp p a
    · exact upper_atom.mp (h q) b
  · rintro ⟨p,t,d,q⟩
    refine ⟨r,t,?_,p,q⟩
    exact Group.ext fun _ => ⟨Or.inl,fun e => e.elim id (fun b => d b)⟩

/-- A lower witness must satisfy the bound on the *same* local rows. -/
theorem resource_bounds (F : HProp Loc) (φ : Value Loc → HProp Loc) (Q : Ctx Loc) :
    Resource F (Both (Upper (Atom φ)) (Lower Q)) =
    Both (Resource F (Upper (Atom φ))) (Lower (Resource F (Both (Upper (Atom φ)) Q))) := by
  have e : Both (Upper (Atom φ)) (Lower Q) =
      Plus (Upper (Atom φ)) (Both (Upper (Atom φ)) Q) := by
    rw [plus_upper (fun _ h => h.1)]
    funext r; apply propext
    constructor
    · rintro ⟨p,s,d,h⟩
      exact ⟨p,s,d,upper_atom.mpr (fun _ b => upper_atom.mp p (d b)),h⟩
    · rintro ⟨p,s,d,_,h⟩; exact ⟨p,s,d,h⟩
  rw [e,resource_plus,resource_upper_atom,plus_upper]
  rw [← resource_upper_atom]
  rintro _ ⟨s,Z,d,h,_⟩; exact ⟨s,Z,d,h⟩

/-- An initially empty local heap leaves the pure value test untouched. -/
theorem resource_empty_post (F : HProp Loc) (p : Value Loc → Prop) :
    Resource F (Upper (Atom (fun v h => p v ∧ emp h))) =
      Upper (Atom (fun v h => p v ∧ F h)) := by
  rw [resource_upper_atom]
  have e (v : Value Loc) : hsep (fun h => p v ∧ emp h) F = fun h => p v ∧ F h := by
    funext h; apply propext; constructor
    · rintro ⟨l,f,_,rfl,⟨q,g⟩,b⟩
      change l = Heap.emp at g
      exact ⟨q,by simpa [g] using b⟩
    · rintro ⟨q,b⟩
      exact ⟨Heap.emp,h,Heap.emp_disj _,(Heap.emp_join _).symm,⟨q,rfl⟩,b⟩
  exact congrArg (fun ψ => Upper (Atom ψ)) (funext e)

end
end CSL
