import CSL.Answers
import CSL.Snapshot

/-! Recover an entire relation on data by testing a client that
pairs each request with its result. A valid batch can contain silent
requests. The client checks the set of pairs and a heap assertion,
without checking which heap accompanied which pair. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {A : Value Loc → Prop}
  {D : Value Loc → Value Loc → Prop} {P : Ctx Loc} {F : HProp Loc} {p : Loc}

/-- The triple allows correlations, repeated requests and different
heaps for the two witnesses to any two required answers. We can still
recover a complete outcome for each key, including the empty outcome. -/
theorem batch_iff (k : Var → Expr Loc)
    (input : ∀ i, A i → ∀ s : Renaming Loc, s.act i = i)
    (output : ∀ i, A i → ∀ v, D i v → ∀ s : Renaming Loc, s.act v = v)
    (live : ∃ i v, A i ∧ D i v) (space : ∀ h, F h → h.get p = none)
    (pre : P ⊢ᶜ Resource F (Atom fun i g => A i ∧ emp g)) (sat : ∃ r, P r) :
    Triple P (fromInput fun x => [heap| (x,{k x})])
        (Resource F (Atom fun z g => (∃ i v, A i ∧ D i v ∧ z = .pair i v) ∧ emp g)) ↔
      ∀ i, A i → ∀ a z, fromInput k (i,Heap.emp) a z ↔
        ∃ v, D i v ∧ z = some (v,Heap.emp) := by
  rw [triple_resource_values_iff ?_]
  · constructor
    · rintro ⟨bound,must⟩ i member
      obtain ⟨r,hr⟩ := sat
      obtain ⟨all,each⟩ := resource_values.mp (pre hr)
      apply recover_answers (input i member) (output i member)
      · obtain ⟨h,m⟩ := each i member
        refine recover_bound (input i member) ?_ (space h (all _ m).2) ?_
        · intro s u d
          have eq := output i member _ d s
          rw [s.twice] at eq
          exact eq.symm ▸ d
        · rintro (_|y) run
          · obtain ⟨_,e,_⟩ := bound hr m _ _ ((pair_fault k _ _).mpr run)
            contradiction
          obtain ⟨w,e,⟨j,v,_,d,b⟩,f⟩ :=
            bound hr m _ _ ((pair_exit k _ _ _).mpr ⟨y,run,rfl⟩)
          cases Option.some.inj e
          change Value.pair i y.1 = .pair j v at b
          cases b
          exact ⟨y,rfl,d,space _ f⟩
      · intro v d
        obtain ⟨⟨u,h⟩,_,w⟩ := must (.pair i v) ⟨i,v,member,d,rfl⟩ hr
        have hit (a) : u = i ∧ ∃ y, fromInput k (u,h) a (some y) ∧ y.1 = v := by
          obtain ⟨z,out,q⟩ := w a
          obtain ⟨y,run,rfl⟩ := (pair_exit k _ _ _).mp out
          change Value.pair u y.1 = .pair i v at q
          exact ⟨(Value.pair.inj q).1,y,run,(Value.pair.inj q).2⟩
        cases (hit .allFree).1
        exact ⟨h,fun a => (hit a).2⟩
    · intro spec
      have atHeap (i) (m : A i) := (fromInput_prog k).answers_frame (spec i m)
      constructor
      · rintro r u ⟨i,h⟩ m a (_|y) run
        obtain ⟨d,f⟩ := (resource_values.mp (pre u)).1 _ m
        · have bad := (pair_fault k _ _).mp run
          obtain ⟨_,_,e⟩ := (atHeap i d h a _).mp bad
          contradiction
        · obtain ⟨d,f⟩ := (resource_values.mp (pre u)).1 _ m
          obtain ⟨x,out,rfl⟩ := (pair_exit k _ _ _).mp run
          obtain ⟨v,l,e⟩ := (atHeap i d h a _).mp out
          cases Option.some.inj e
          exact ⟨_,rfl,⟨i,v,d,l,rfl⟩,f⟩
      · rintro _ ⟨i,v,m,d,rfl⟩ r u
        obtain ⟨h,t⟩ := (resource_values.mp (pre u)).2 _ m
        refine ⟨(i,h),t,fun a => ⟨(.pair i v,h),(pair_exit k _ _ _).mpr ?_,rfl⟩⟩
        exact ⟨(v,h),(atHeap i m h a _).mpr ⟨v,d,rfl⟩,rfl⟩
  · obtain ⟨i,v,m,d⟩ := live
    exact ⟨.pair i v,i,v,m,d,rfl⟩

/-- If every request has a reply, the whole right side is expressible
using ordinary triples with the service formally applied to its input. -/
theorem batch_triples_iff (k : Var → Expr Loc)
    (input : ∀ i, A i → ∀ s : Renaming Loc, s.act i = i)
    (output : ∀ i, A i → ∀ v, D i v → ∀ s : Renaming Loc, s.act v = v)
    (responds : ∀ i, A i → ∃ v, D i v) (space : ∀ h, F h → h.get p = none)
    (pre : P ⊢ᶜ Resource F (Atom fun i g => A i ∧ emp g)) (sat : ∃ r, P r) :
    Triple P (fromInput fun x => [heap| (x,{k x})])
        (Resource F (Atom fun z g => (∃ i v, A i ∧ D i v ∧ z = .pair i v) ∧ emp g)) ↔
      ∀ i, A i → Triple (AtRow (i,Heap.emp)) (fromInput k) (Atom fun v g => D i v ∧ emp g) := by
  obtain ⟨r,hr⟩ := sat
  obtain ⟨x,m⟩ := r.live
  have a := ((resource_values.mp (pre hr)).1 x m).1
  obtain ⟨v,d⟩ := responds _ a
  rw [batch_iff k input output ⟨_,v,a,d⟩ space pre ⟨r,hr⟩]
  exact ⟨fun u i t => Triple.of_answers (responds i t) (u i t),
    fun u i t => (u i t).at_answers⟩

end
end CSL.HeapLang
