import CSL.Borrow

/-! A coarsest observation at each depth does not imply a least family
of policies for checking all contracts at that depth. -/
namespace CSL.HeapLang
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {D : Allocator Loc → Prop}

/-- Necessary even if testing is only meant to cover public programs.
The policies witnessing the different heaps may be different. -/
theorem public_tests_local
    (full : ∀ k : Var → Expr Loc, ∀ P Q, Tests D P (fromInput k) Q → Triple P (fromInput k) Q)
    (h : Heap Loc) (ps : List Loc) (ne : ps ≠ []) (clear : ∀ p ∈ ps, h.get p = none) :
    ∃ b, D b ∧ ∀ p, b.offers h p ↔ p ∈ ps := by
  cases ps with
  | nil => contradiction
  | cons p ps => exact (borrow_tests_iff ps.length).mp (full _) h _ rfl clear

private theorem large_at (h : Heap Loc) (R : Loc → Prop) (m : ∃ p, R p)
    (clear : ∀ p, R p → h.get p = none) :
    ∃ a : Allocator Loc, ¬ a.FiniteExtras ∧ ∀ p, a.offers h p ↔ R p := by
  obtain ⟨a,u,r⟩ := policy_at h R m clear
  refine ⟨a,?_,u⟩
  rintro ⟨pick,t,c⟩
  obtain ⟨p,e⟩ := h.fresh
  let k := h.put p (some .unit)
  have d : k ≠ h := by
    intro eq
    have f : k.get p = some .unit := Heap.get_put ..
    rw [eq,e] at f; cases f
  obtain ⟨l,g⟩ := k.finite
  obtain ⟨q,b⟩ := InfiniteLoc.fresh (pick k :: (l ++ t.map Prod.snd))
  simp only [List.mem_cons,List.mem_append,not_or] at b
  have j : a.offers k q := by rw [r _ d]; exact g q b.2.1
  exact b.2.2 (List.mem_map.mpr ⟨(k,q),((c k q).mp j).resolve_left b.1,rfl⟩)

/-- Two disjoint test families both work at every positive depth.
There is no least such family by inclusion, even for one fixed depth. -/
theorem borrow_test_alternatives (n : Nat) :
    let f := fromInput (Loc := Loc) fun x => pair (var x) (borrow (n+1) x)
    let full := fun D => ∀ P Q, Tests D P f Q → Triple P f Q
    full Allocator.FiniteExtras ∧ full (fun a => ¬ a.FiniteExtras) ∧
      ¬ ∃ D, full D ∧ ∀ E, full E → ∀ a, D a → E a := by
  intro f full
  have u : full Allocator.FiniteExtras :=
    fun _ _ t => t.complete (fromInput_prog _).finite_evidence (fun _ m => m)
  have v : full (fun a => ¬ a.FiniteExtras) := by
    apply (borrow_tests_iff n).mpr
    intro h ps l clear
    apply large_at h (fun p => p ∈ ps) _ clear
    cases ps with
    | nil => cases l
    | cons p _ => exact ⟨p,List.mem_cons_self⟩
  refine ⟨u,v,?_⟩
  rintro ⟨D,g,w⟩
  obtain ⟨p,_⟩ := InfiniteLoc.fresh ([] : List Loc)
  obtain ⟨a,b,_⟩ := (borrow_tests_iff n).mp g .emp
    (List.replicate (n+1) p) List.length_replicate (fun _ _ => rfl)
  exact w _ v a b (w _ u a b)


/-- At a fixed visible singleton even mixing arbitrarily many policies
that agree on every n-slot test cannot in general recover the next
joint observation. All runs here are total and leave the heap empty. -/
theorem borrow_strict (n : Nat) :
    let x : Row Loc := (.unit,.emp)
    let f := fun m => fromInput (Loc := Loc) fun v => pair (var v) (borrow m v)
    ∃ X Y : Collect Loc, Sees X (Group.one x) ∧ Sees Y (Group.one x) ∧
      observe (extend (f n) X) = observe (extend (f n) Y) ∧
      observe (extend (f (n+1)) X) ≠ observe (extend (f (n+1)) Y) := by
  intro x f
  obtain ⟨r,_,inj⟩ := InfiniteLoc.distinct ([] : List Loc)
  let ps := (List.finRange (n+1)).map (fun i => r i.val)
  have len : ps.length = n+1 := by simp [ps]
  have unique : ps.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro i j d e
    rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun h => d (Fin.ext h)) with h|h
    · exact inj _ _ h e
    · exact inj _ _ h e.symm
  let X : Collect Loc := fixed Allocator.allFree (Group.one x)
  let Y : Collect Loc := fun a z => (∃ p ∈ ps, ¬ a.offers .emp p) ∧ z = some x
  have realize (qs : List Loc) (l : qs.length ≤ n) :
      ∃ a, Y a (some x) ∧ ∀ p ∈ qs, a.offers x.2 p := by
    have bad : ¬ ps ⊆ qs := by
      intro k; have b := unique.length_le_of_subset k; omega
    have missing : ∃ p ∈ ps, p ∉ qs := by
      apply Classical.byContradiction; intro h; exact bad (fun p m => Classical.byContradiction fun u => h ⟨p,m,u⟩)
    obtain ⟨p,k,d⟩ := missing
    obtain ⟨w,g⟩ := InfiniteLoc.fresh [p]
    obtain ⟨a,h,_⟩ := policy_at .emp (fun q => q ≠ p)
      ⟨w,by simpa using g⟩ (fun _ _ => rfl)
    exact ⟨a,⟨⟨p,k,fun e => (h p).mp e rfl⟩,rfl⟩,fun q m =>
      (h q).mpr fun e => d (e ▸ m)⟩
  obtain ⟨a,t,_⟩ := realize [] (Nat.zero_le n)
  have sees : Sees Y (Group.one x) := by
    refine ⟨(by rintro ⟨_,_,b⟩; cases b),fun y => ⟨?_,?_⟩⟩
    · rintro ⟨_,_,e⟩; exact Option.some.inj e
    · rintro rfl; exact ⟨a,t⟩
  refine ⟨X,Y,fixed_sees ..,sees,?_,?_⟩
  · unfold X; rw [observe_fixed_one]
    funext z; apply propext
    constructor
    · intro u
      obtain ⟨qs,l,_,e⟩ := (borrow_pair ..).mp u
      obtain ⟨b,k,g⟩ := realize qs (Nat.le_of_eq l)
      exact ⟨b,(Outcome.bind_mem ..).mpr (.inr ⟨x,k,(borrow_pair ..).mpr ⟨qs,l,g,e⟩⟩)⟩
    · rintro ⟨b,u⟩
      rcases (Outcome.bind_mem ..).mp u with ⟨_,_,j⟩|⟨y,⟨_,e⟩,z'⟩
      · cases j
      cases Option.some.inj e
      obtain ⟨qs,l,_,e⟩ := (borrow_pair ..).mp z'
      exact (borrow_pair ..).mpr ⟨qs,l,fun _ _ => rfl,e⟩
  · intro e
    have u : observe (extend (f (n+1)) X) (some (.pair x.1 (pointers ps),x.2)) :=
      (borrow_read X x ps len).mpr ⟨.allFree,⟨rfl,x,rfl,rfl⟩,fun _ _ => rfl⟩
    rw [e] at u
    obtain ⟨b,⟨⟨p,m,d⟩,_⟩,k⟩ := (borrow_read Y x ps len).mp u
    exact d (k p m)

end
end CSL.HeapLang
