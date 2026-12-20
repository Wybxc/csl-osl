import CSL.CommandTransport
import CSL.CommandPlacement
import CSL.CommandFootprint

/-! Can a client establish a standalone library requirement? A caller
footprint with a maximal model can be removed when all local inputs and
specified outputs use only a fixed set of private names. The command
may allocate and compare arbitrary fresh identities in the meantime. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {c : (Fin n → Loc) → Cmd Loc}
  {P Q : HCtx Loc} {F : HProp Loc} {xs : List Loc}

/-- Invert a points-to assertion at a mapped address. Other cells
remain in the image, as described by the residual assertion. -/
theorem Embedding.pull_cell {h : Heap Loc} {v : Value Loc} {s : Embedding Loc} {p q : Loc}
    (fix : s.loc p = q)
    (m : hsep (pt (.loc q) v) F (s.heap h)) :
    ∃ w, v = w.mapLoc s.loc ∧
      hsep (pt (.loc p) w) (fun g => F (s.heap g)) h := by
  obtain ⟨g,free,good,eq⟩ := (cell_split q).mp m
  have e := s.get h p
  rw [fix,eq,Heap.get_put] at e
  obtain ⟨w,old,rfl⟩ := Option.map_eq_some_iff.mp e.symm
  refine ⟨w,rfl,(cell_split p).mpr ⟨h.put p none,Heap.get_put ..,?_,?_⟩⟩
  · simpa only [s.put,Option.map_none,fix,eq,Heap.put_put,Heap.put_same free]
  · rw [Heap.put_put,Heap.put_same old]

theorem within.cell {p : Loc} {w : Value Loc} {h : Heap Loc}
    (key : p ∈ xs) (val : Literal w) (cell : pt (.loc p) w h) : within xs h := by
  rw [pt_loc] at cell
  subst h
  intro x v m
  by_cases e : x = p
  · subst x
    rw [Heap.get_cell] at m
    cases Option.some.inj m
    exact ⟨key,fun j _ => val.mapLoc j⟩
  · simp [Heap.cell,Heap.get_other _ _ e] at m

theorem within.join {h g : Heap Loc} (left : within xs h) (right : within xs g) :
    within xs (h.join g) := by
  intro p v m
  change (h.get p).or (g.get p) = some v at m
  cases t : h.get p with
  | none => rw [t] at m; exact right p v m
  | some w => rw [t] at m; exact left p v (t.trans m)

theorem within.disjoint {h f : Heap Loc} (named : within xs h)
    (clear : ∀ p ∈ xs, f.get p = none) : h.disj f := by
  intro p
  cases e : h.get p with
  | none => exact .inl rfl
  | some v => exact .inr (clear p (named p v e).1)

private theorem recover_frame {u : Group (Heap Loc)} {f : Heap Loc} {s : Embedding Loc}
    (full : ∀ g, F g → (∀ p v, f.get p = some v → g.get p = some v) → g = f)
    (clear : ∀ p ∈ xs, f.get p = none)
    (keep : ∀ h p v, f.get p = some v → (s.heap h).get p = some v)
    (named : Upper (Atom (within xs)) u)
    {h x g : Heap Loc} (i : u.has x) (j : F g) (split : s.heap h = x.join g) : g = f := by
  apply full _ j
  intro p v m
  have miss : x.get p = none := ((upper_atom.mp named i).disjoint clear p).resolve_right
    (by rw [m]; simp)
  have hit := keep h p v m
  rw [split] at hit
  change (x.get p).or (g.get p) = some v at hit
  rw [miss] at hit
  exact hit

/-- Only names at the two contract boundaries are restricted.
The intermediate heaps, policy, loops and choice families are free.
One maximal model of the frame suffices. Other models may have
completely different contents or domains. -/
theorem Source.frame_iff (src : Source c) (ι : Fin n → Loc) (xs : List Loc)
    (ports : ∀ i, ι i ∈ xs) (f : Heap Loc) (model : F f)
    (full : ∀ g, F g → (∀ p v, f.get p = some v → g.get p = some v) → g = f)
    (clear : ∀ p ∈ xs, f.get p = none)
    (pre : P ⊢ᶜ Upper (Atom (within xs))) (post : Q ⊢ᶜ Upper (Atom (within xs))) :
    Triple (Resource F P) (c ι) (Resource F Q) ↔ Triple P (c ι) Q := by
  refine ⟨fun t => ?_,fun t => frame t (src.program ι) F⟩
  obtain ⟨s,fix,place,keep⟩ := Embedding.beside xs f clear
  have wire : s.loc ∘ ι = ι := funext fun i => fix _ (ports i)
  apply src.pull (A := Resource F P) (B := Resource F Q) s ι _ _ (by rwa [wire])
  · intro r p
    refine ⟨r,p,?_,?_⟩
    · rintro _ ⟨h,m,rfl⟩
      have ok := upper_atom.mp (pre p) m
      exact ⟨h,f,ok.disjoint clear,place _ ok,m,model⟩
    · intro h m
      have ok := upper_atom.mp (pre p) m
      exact ⟨f,ok.disjoint clear,model,h,m,(place _ ok).symm⟩
  · rintro r ⟨u,q,cover,live⟩
    have eq : r = u := by
      apply Group.ext
      intro h
      constructor
      · intro m
        obtain ⟨g,y,_,e,i,j⟩ := cover _ ⟨h,m,rfl⟩
        rw [recover_frame full clear keep (post q) i j e,← place _ (upper_atom.mp (post q) i)] at e
        rwa [s.heap_inj e]
      · intro m
        obtain ⟨y,_,j,g,i,e⟩ := live h m
        rw [recover_frame full clear keep (post q) m j e.symm,← place _ (upper_atom.mp (post q) m)] at e
        rwa [s.heap_inj e]
    rwa [eq]

/-- A caller need not disclose the content of a private cell. It may
even point into the local heap. Only its own key must be absent. -/
theorem Source.frame_cell_iff (src : Source c) (ι : Fin n → Loc) (xs : List Loc)
    (ports : ∀ i, ι i ∈ xs) (b : Loc) (away : b ∉ xs)
    (pre : P ⊢ᶜ Upper (Atom (within xs))) (post : Q ⊢ᶜ Upper (Atom (within xs))) :
    let F : HProp Loc := fun g => ∃ w, pt (.loc b) w g
    Triple (Resource F P) (c ι) (Resource F Q) ↔ Triple P (c ι) Q := by
  intro F
  apply src.frame_iff ι xs ports (Heap.cell b .unit) ⟨.unit,by simp⟩ _ _ pre post
  · rintro g ⟨v,u⟩ extend
    rw [pt_loc] at u
    subst g
    have m := extend b _ (Heap.get_cell ..)
    rw [Heap.get_cell] at m
    rw [Option.some.inj m]
  · intro p t
    exact Heap.get_other _ _ (fun eq => away (eq ▸ t))

end
end CSL.Cmd
