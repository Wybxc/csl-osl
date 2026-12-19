import CSL.CommandFrame
import CSL.CommandUpdate
import CSL.CommandControl

/-! A library may keep a request's identifying fields intact while
returning different pointers for different requests. A visible test on
those fields recovers a whole contribution, without a product postcondition. -/
namespace CSL.Cmd
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {P Q : HCtx Loc} {c : Cmd Loc}
  {T S : Group (Heap Loc)} {G : HProp Loc}

/-- Test the whole heap and keep every matching heap. An empty slice
satisfies the conditional assertion without witnessing progress. -/
def Cond (F : HProp Loc) (P : HCtx Loc) : HCtx Loc := fun r =>
  ∀ s : Group (Heap Loc), (∀ h, s.has h ↔ r.has h ∧ F h) → P s

/-- A cover can overlap. Every input piece retains all policy sources
of each of its whole heaps by the ordinary input sum rule. -/
theorem fiberwise [Nonempty I] (t : Triple P c Q) (hc : Program c)
    (B : I → Group (Heap Loc)) :
    Triple (Sep P (Atom (Group.merge B).has)) c
      (SumOf (fun i => Resource (B i).has Q)) := by
  apply (Triple.sumOf (A := fun i => Resource (B i).has P)
    (fun i => frame t hc (B i).has)).strengthen
  rintro r ⟨s,u,p,b,d,e⟩
  have eq : u = Group.merge B := Group.ext b
  subst u
  let pieces (i : I) : Group (Heap Loc) :=
    ⟨hsep s.has (B i).has, by
      obtain ⟨h,m⟩ := s.live
      obtain ⟨f,k⟩ := (B i).live
      exact ⟨_,h,f,d h m f ⟨i,k⟩,rfl,m,k⟩⟩
  refine ⟨pieces,Group.ext ?_,fun i => ⟨s,p,fun _ m => m,?_⟩⟩
  · intro g
    rw [e]
    constructor
    · rintro ⟨h,f,o,a,hx,i,fx⟩
      exact ⟨i,h,f,o,a,hx,fx⟩
    · rintro ⟨i,h,f,o,a,hx,fx⟩
      exact ⟨h,f,o,a,hx,i,fx⟩
  · intro h m
    obtain ⟨f,k⟩ := (B i).live
    have o := d h m f ⟨i,k⟩
    exact ⟨f,o,k,h,f,o,rfl,m,k⟩

/-- The distinguished member of the cover is S. All remaining
backgrounds are covered by singletons, including when there are none. -/
theorem readFiber (t : Triple P c Q) (hc : Program c) (sub : S ≤ T)
    (read : ∀ u, Q u → ∀ g, u.has g → ∀ f, T.has f → g.disj f →
      (G (g.join f) ↔ S.has f)) :
    Triple (Sep P (Atom T.has)) c
      (Both (Lower (Upper (Atom G))) (Cond G (Resource S.has Q))) := by
  let J := {f : Heap Loc // T.has f ∧ ¬ S.has f}
  let B : Option J → Group (Heap Loc)
    | none => S
    | some f => Group.one f.val
  have cover : Group.merge B = T := by
    apply Group.ext
    intro f
    constructor
    · rintro ⟨(_|a),m⟩
      · exact sub m
      · change f = a.val at m
        exact m.symm ▸ a.property.1
    · intro m
      by_cases k : S.has f
      · exact ⟨none,k⟩
      · exact ⟨some ⟨f,m,k⟩,rfl⟩
  have groups := fiberwise t hc B
  rw [cover] at groups
  apply groups.weaken
  rintro _ ⟨v,rfl,a⟩
  have part (h) : (v none).has h ↔ (Group.merge v).has h ∧ G h := by
    constructor
    · intro m
      obtain ⟨u,q,k,_⟩ := a none
      obtain ⟨g,f,d,rfl,x,y⟩ := k h m
      exact ⟨⟨none,m⟩,(read u q g x f (sub y) d).mpr y⟩
    · rintro ⟨⟨(_|i),m⟩,e⟩
      · exact m
      · obtain ⟨u,q,k,_⟩ := a (some i)
        obtain ⟨g,f,d,rfl,x,y⟩ := k h m
        change f = i.val at y
        subst f
        exact False.elim (i.property.2 ((read u q g x _ i.property.1 d).mp e))
  constructor
  · obtain ⟨h,m⟩ := (v none).live
    exact lower_upper_atom.mpr ⟨h,(part h).mp m⟩
  · intro s m
    have eq : s = v none := Group.ext fun h => (m h).trans (part h).symm
    rw [eq]
    exact a none


/-- Both arms are present. Each arm can use its specification on
the entire corresponding slice, including correlations within it. -/
theorem branch_slices {e : Expr Loc} {k : Cmd Loc} {D : HCtx Loc}
    {A : Bool → HCtx Loc}
    (valid : P ⊢ᶜ Upper (Atom (fun h => ∃ b, e h = some (.bool b))))
    (present : ∀ b, P ⊢ᶜ Both
      (Lower (Upper (Atom (fun h => e h = some (.bool b)))))
      (Cond (fun h => e h = some (.bool b)) (A b)))
    (yes : Triple (A true) c Q) (no : Triple (A false) k D) :
    Triple P (branch e c k) (Plus Q D) := by
  let side (b : Bool) := Both (A b) (Upper (Atom (fun h => e h = some (.bool b))))
  have y : Triple (side true) (branch e c k) Q :=
    branch_yes (fun _ m => m.2) (yes.strengthen (fun _ m => m.1))
  have n : Triple (side false) (branch e c k) D :=
    branch_no (fun _ m => m.2) (no.strengthen (fun _ m => m.1))
  apply (y.plus n).strengthen
  intro r m
  let piece (b) : Group (Heap Loc) :=
    ⟨fun h => r.has h ∧ e h = some (.bool b), lower_upper_atom.mp (present b m).1⟩
  have part (b) : side b (piece b) :=
    ⟨(present b m).2 _ (fun _ => Iff.rfl),upper_atom.mpr fun _ a => a.2⟩
  refine plus_iff.mpr ⟨piece true,piece false,Group.ext ?_,part _,part _⟩
  intro h
  constructor
  · intro u
    obtain ⟨(_|_),v⟩ := upper_atom.mp (valid m) u
    · exact .inr ⟨u,v⟩
    · exact .inl ⟨u,v⟩
  · rintro (v|v) <;> exact v.1


/-- A Boolean decision readable from the background alone is enough.
The library can output a different set of handles in each branch.
Nothing about the library's postcondition has to be tight. -/
theorem frame_decision {e : Expr Loc} (t : Triple P c Q) (hc : Program c)
    (test : ReadOnly e) (F : Bool → HProp Loc)
    (decision : ∀ b f, F b f → e f = some (.bool b)) :
    Triple (Sep P (Plus (Atom (F true)) (Atom (F false)))) c
      (Both (Upper (Atom (fun h => ∃ b, e h = some (.bool b))))
        (AllOf fun b => Both (Lower (Upper (Atom (fun h => e h = some (.bool b)))))
          (Cond (fun h => e h = some (.bool b)) (Resource (F b) Q)))) := by
  have read b g f (d : Heap.disj g f) (m : F b f) :
      e (g.join f) = some (.bool b) := by
    rw [Heap.join_comm d]
    exact test.frame d.symm (decision _ _ m)
  rintro X ⟨r,obs,u,v,p,parts,d,z⟩
  obtain ⟨l,n,rfl,a,y⟩ := plus_iff.mp parts
  have flags b f : F b f → (l.union n).has f := by
    cases b
    · exact fun m => .inr ((y f).mpr m)
    · exact fun m => .inl ((a f).mpr m)
  have which f (m : (l.union n).has f) : ∃ b, F b f := by
    rcases m with k|k
    · exact ⟨true,(a f).mp k⟩
    · exact ⟨false,(y f).mp k⟩
  have input : Resource (l.union n).has P r := by
    refine ⟨u,p,fun h m => (z h).mp m,?_⟩
    intro h m
    obtain ⟨f,k⟩ := (l.union n).live
    exact ⟨f,d h m f k,k,(z _).mpr ⟨h,f,d h m f k,rfl,m,k⟩⟩
  obtain ⟨s,out,w,q,h,_⟩ := (frame t hc _).run obs input
  refine ⟨s,out,upper_atom.mpr ?_,?_⟩
  · intro x m
    obtain ⟨g,f,o,rfl,_,k⟩ := h _ m
    obtain ⟨b,j⟩ := which f k
    exact ⟨b,read b g f o j⟩
  · intro b
    have inhabited : ∃ f, F b f := by
      cases b
      · obtain ⟨f,m⟩ := n.live
        exact ⟨f,(y f).mp m⟩
      · obtain ⟨f,m⟩ := l.live
        exact ⟨f,(a f).mp m⟩
    let chosen : Group (Heap Loc) := ⟨F b,inhabited⟩
    have sub : chosen ≤ l.union n := fun {f} m => flags b f m
    have pick := readFiber (G := fun g => e g = some (.bool b)) t hc sub (by
      intro _ _ g _ f m o
      constructor
      · intro j
        obtain ⟨i,k⟩ := which f m
        have same := Option.some.inj ((read i g f o k).symm.trans j)
        cases Value.bool.inj same
        exact k
      · exact read _ _ _ o)
    obtain ⟨_,same,k⟩ := pick.run obs ⟨u,_,p,fun _ => Iff.rfl,d,z⟩
    exact same.unique out ▸ k


/-- Link a service to a client that branches on caller-owned data.
Both decisions occur. Each continuation can rely on its own footprint. -/
theorem branch_frame {e : Expr Loc} {k l : Cmd Loc} {A B : HCtx Loc}
    (t : Triple P c Q) (hc : Program c) (test : ReadOnly e)
    (F : Bool → HProp Loc) (decision : ∀ b f, F b f → e f = some (.bool b))
    (yes : Triple (Resource (F true) Q) k A)
    (no : Triple (Resource (F false) Q) l B) :
    Triple (Sep P (Plus (Atom (F true)) (Atom (F false))))
      (c ;; branch e k l) (Plus A B) :=
  (frame_decision t hc test F decision).bind
    (branch_slices (A := fun b => Resource (F b) Q)
      (fun _ m => m.1) (fun b _ m => m.2 b) yes no)

end
end CSL.Cmd
