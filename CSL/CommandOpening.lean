import CSL.CommandSlotContents
import CSL.CommandIsolation

/-! When may a client test an already installed cell in place of
opening one? Keep the policy on every heap where the descriptor
still records the new target. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {d t : Loc} {P R : HCtx Loc}
  {k : Cmd Loc} {old w : Value Loc} {h : Heap Loc}

/-- Request exactly t on one input heap. The policy restrictions
agree beside any frame incompatible with that heap. -/
private theorem offer_at (free : h.get t = none) (a : Allocator Loc) :
    ∃ b : Allocator Loc, (∀ p, b.offers h p ↔ p = t) ∧
      ∀ f, (∀ g : Heap Loc, g.disj f → g.join f ≠ h) → b.down f = a.down f := by
  let b : Allocator Loc :=
    { offers := fun g => if g = h then fun p => p = t else a.offers g
      ready := by
        intro g; split
        · exact ⟨t,rfl⟩
        · exact a.ready g
      clear := by
        intro g p; split
        · next e => subst g; rintro rfl; exact free
        · exact fun m => a.clear m }
  have fields (u v : Allocator Loc) (e : u.offers = v.offers) : u = v := by
    cases u; cases v; congr
  refine ⟨b,by intro p; simp [b],fun f apart => fields _ _ ?_⟩
  funext g
  by_cases sep : g.disj f
  · rw [Allocator.down_offers _ sep,Allocator.down_offers _ sep]
    simp [b,apart g sep]
  · simp only [Allocator.down,ite_eq_right sep]

private theorem opened (vacant : h.get d = none) (free : h.get t = none)
    (dt : d ≠ t) (w : Value Loc) (b : Allocator Loc)
    (only : ∀ p, b.offers (h.join (Heap.cell d old)) p ↔ p = t) :
    ∀ z, alloc (val (.loc d)) (val w) (h.join (Heap.cell d old)) b z ↔
      z = some ((h.join (Heap.cell t w)).join (Heap.cell d (.loc t))) := by
  intro z
  have root : (h.join (Heap.cell d old)).get d = some old := by
    rw [add_cell vacant,Heap.get_put]
  have empty : (h.join (Heap.cell t w)).get d = none := by
    rw [add_cell free,Heap.get_other _ _ dt,vacant]
  rw [alloc,slot_val d root]
  simp only [val,only,exists_eq_left]
  rw [add_cell empty,add_cell free,add_cell vacant]
  have erase : ((h.put d (some old)).put t (some w)).put d (some (.loc t)) =
      (h.put t (some w)).put d (some (.loc t)) := by
    apply Heap.ext; intro p
    by_cases e : p = d
    · subst p; simp
    rw [Heap.get_other _ _ e,Heap.get_other _ _ e]
    by_cases i : p = t
    · subst p; simp
    rw [Heap.get_other _ _ i,Heap.get_other _ _ i,Heap.get_other _ _ e]
  rw [erase]

/-- At entry t is free. While the newly acquired cell is held,
the original entry cannot recur. Force exactly t at entry while
preserving the full policy restricted beside the two cells. -/
theorem open_preserving (vacant : h.get d = none) (free : h.get t = none)
    (dt : d ≠ t) (old w : Value Loc) (a : Allocator Loc) :
    let f := (Heap.cell t w).join (Heap.cell d (.loc t))
    ∃ b, (∀ z, alloc (val (.loc d)) (val w) (h.join (Heap.cell d old)) b z ↔
      z = some (h.join f)) ∧ b.down f = a.down f := by
  intro f
  have fresh : (h.join (Heap.cell d old)).get t = none := by
    rw [add_cell vacant,Heap.get_other _ _ dt.symm,free]
  obtain ⟨b,only,same⟩ := offer_at fresh a
  refine ⟨b,?_,same _ ?_⟩
  · unfold f
    rw [← Heap.join_assoc]
    exact opened vacant free dt w b only
  intro g cut eq
  have present : (g.join f).get t = some w := by
    rw [Heap.join_comm cut]
    exact Heap.join_owned (Heap.join_owned (Heap.get_cell ..))
  rw [eq,fresh] at present
  contradiction

private theorem replay_install {A : Loc → Prop}
    (test : Triple (Resource (pt (.loc d) old) P)
      (alloc (val (.loc d)) (val w) ;; k) R)
    (stable : ∀ s, P s → ∀ h, s.has h → ∀ t, A t → h.get d = none →
      h.get t = none → d ≠ t → ∀ a b : Allocator Loc,
        (∀ f, (∀ g : Heap Loc, g.disj f → g.join f ≠ h.join (Heap.cell d old)) →
          b.down f = a.down f) →
        let g := (h.join (Heap.cell t w)).join (Heap.cell d (.loc t))
        k g a = k g b) :
    Triple (Resource (fun f => ∃ t, A t ∧
      hsep (pt (.loc d) (.loc t)) (pt (.loc t) w) f) P) k R := by
  apply Triple.replay_resource test
  rintro s m h i f ⟨t,diff,cut⟩ sep a
  rw [hsep_comm] at cut
  simp only [pt_loc] at cut
  obtain ⟨_,_,dis,rfl,rfl,rfl⟩ := cut
  obtain ⟨free,vacant⟩ := (Heap.disj_join ..).mp sep
  have dt : d ≠ t := by
    intro e; subst t; simpa using dis d
  rw [beside_cell] at free vacant
  have fresh : (h.join (Heap.cell d old)).get t = none := by
    rw [add_cell vacant,Heap.get_other _ _ dt.symm,free]
  obtain ⟨b,only,same⟩ := offer_at fresh a
  refine ⟨Heap.cell d old,b,by simp,(beside_cell ..).mpr vacant,?_⟩
  rw [← Heap.join_assoc,stable s m h i t diff vacant free dt a b same]
  funext z
  exact propext (seq_single _ (opened vacant free dt w b only) z).symm

/-- Reflection for targets different from the old root value.
The continuation can consult the policy, but must agree when its
restrictions beside the descriptor agree. No safety, progress or
union closure premise on individual continuations is required. -/
theorem supplied_of_allocated
    (test : Triple (Resource (pt (.loc d) old) P)
      (alloc (val (.loc d)) (val w) ;; k) R)
    (stable : ∀ s, P s → ∀ h, s.has h → ∀ t, old ≠ .loc t → h.get d = none →
      h.get t = none → d ≠ t → ∀ a b : Allocator Loc,
        b.down (Heap.cell d (.loc t)) = a.down (Heap.cell d (.loc t)) →
        let g := (h.join (Heap.cell t w)).join (Heap.cell d (.loc t))
        k g a = k g b) :
    Triple (Resource (fun f => ∃ t, old ≠ .loc t ∧
      hsep (pt (.loc d) (.loc t)) (pt (.loc t) w) f) P) k R := by
  apply replay_install test
  intro s m h i t diff vacant free dt a b agree
  apply stable s m h i t diff vacant free dt a b
  apply agree
  intro g clear eq
  have read := congrArg (fun y : Heap Loc => y.get d) eq
  rw [beside_cell] at clear
  simp only [add_cell clear,add_cell vacant,Heap.get_put,Option.some.injEq] at read
  exact diff read.symm

/-- The prefix is run at two fixed policies. Only actual calls
of the suffix require a second agreement argument. -/
theorem seq_policy {c : Cmd Loc} {a b : Allocator Loc}
    (front : c h a = c h b)
    (next : ∀ g, c h a (some g) → k g a = k g b) :
    (c ;; k) h a = (c ;; k) h b := by
  funext z
  apply propext
  simp only [seq,extend_apply,Outcome.bind_mem,← front]
  apply or_congr Iff.rfl
  exact exists_congr fun g => and_congr_right fun i => by rw [next g i]

/-- The library keeps both cells aside. Later code may consume
them, provided it agrees under policies with the same restriction
beside the installed workspace, on every admitted library exit. -/
theorem allocate_then_iff {Q : HCtx Loc} {l : Cmd Loc}
    (made : Program k) (call : Triple P k Q) (d : Loc) (old w : Value Loc)
    (next : ∀ s, Q s → ∀ g, s.has g → ∀ t, d ≠ t →
      let f := (Heap.cell t w).join (Heap.cell d (.loc t))
      g.disj f → ∀ a b : Allocator Loc, b.down f = a.down f →
        l (g.join f) a = l (g.join f) b) :
    Triple (Resource (pt (.loc d) old) P)
        (alloc (val (.loc d)) (val w) ;; (k ;; l)) R ↔
      Triple (Resource (fun f => ∃ t, hsep (pt (.loc d) (.loc t)) (pt (.loc t) w) f) P)
        (k ;; l) R := by
  refine ⟨fun test => ?_,(allocate_frame (.loc d) old w P (.val _) (fun _ _ => rfl)).bind⟩
  apply Triple.strengthen (replay_install (A := fun _ => True) test _)
  · apply resource_left
    rintro _ ⟨t,m⟩
    exact ⟨t,trivial,m⟩
  intro s p h i t _ vacant free dt a b agree
  let f := (Heap.cell t w).join (Heap.cell d (.loc t))
  have cut : h.disj f := (Heap.disj_join ..).mpr
    ⟨(beside_cell ..).mpr free,(beside_cell ..).mpr vacant⟩
  have same : b.down f = a.down f := by
    apply agree
    intro g _ eq
    have fresh : (g.join f).get t = none := by
      rw [eq,add_cell vacant,Heap.get_other _ _ dt.symm,free]
    simp [f] at fresh
  obtain ⟨u,out,v⟩ := call.run (spread_sees _) p
  have x : spread s (a.down f) (some h) := ⟨h,i,rfl⟩
  have safe := step_safe out x
  have left := made.simulates a h f cut safe
  have right := made.simulates b h f cut (same.symm ▸ safe)
  rw [same] at right
  dsimp only
  rw [Heap.join_assoc]
  apply seq_policy
  · funext z
    exact propext ((left.2 z).trans (right.2 z).symm)
  intro y run
  obtain ⟨g,j,e⟩ := (left.2 _).mp run
  cases Option.some.inj e
  exact next u v g ((exit_iff out g).mpr ⟨_,h,x,j⟩) t dt (left.1 j) a b same

/-- A standalone contract keeps both cells in the frame. Even a
recycled old target is now admissible: the new cell was absent
during the first query and remains live throughout the local call. -/
theorem allocate_iff {Q : HCtx Loc} (made : Program k) (call : Triple P k Q)
    (d : Loc) (old w : Value Loc) :
    Triple (Resource (pt (.loc d) old) P) (alloc (val (.loc d)) (val w) ;; k) R ↔
      Triple (Resource (fun f => ∃ t, hsep (pt (.loc d) (.loc t)) (pt (.loc t) w) f) P)
        k R := by
  have id : k ;; Cmd.skip = k := by
    funext h a
    change (k h a >>= pure) = k h a
    rw [bind_pure]
  have test := allocate_then_iff (R := R) (l := Cmd.skip) made call d old w
    (by intros; rfl)
  rwa [id] at test

variable {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}

/-- A library with no initial path to d satisfies the agreement
premise, even if it can reach the new cell through a dangling pointer.
This case uses the fault-preserving frame, not a safety hypothesis. -/
theorem Source.test_supplied (src : Source lib) (ι : Fin n → Loc)
    (hidden : P ⊢ᶜ Upper (Atom (fun h => ¬ Reachable ι h d)))
    (test : Triple (Resource (pt (.loc d) old) P)
      (Cmd.alloc (val (.loc d)) (val .unit) ;; lib ι) R) :
    Triple (Resource (fun f => ∃ t, old ≠ .loc t ∧
      hsep (pt (.loc d) (.loc t)) (pt (.loc t) .unit) f) P) (lib ι) R := by
  apply supplied_of_allocated test
  intro s m h i t _ clear free dt a b same g
  have cut : (h.join (Heap.cell t .unit)).disj (Heap.cell d (.loc t)) := by
    rw [beside_cell,add_cell free,Heap.get_other _ _ dt,clear]
  have shield : ∀ p, Reachable ι (h.join (Heap.cell t .unit)) p →
      (Heap.cell d (.loc t)).get p = none := by
    intro p reach
    by_cases eq : p = d
    · subst p
      rw [add_cell free] at reach
      exact (upper_atom.mp (hidden m) i (reach.put (by intro q eq; cases eq))).elim
    · exact Heap.get_other _ _ eq
  unfold g
  rw [(src.frame_all a cut shield).2,(src.frame_all b cut shield).2,same]

/-- Checking a supplied cell and checking a real allocation give
the same library contract. Initial root data may vary by row; it
suffices that the test domain includes the empty marker. -/
theorem Source.open_iff {F : HProp Loc} (src : Source lib) (ι : Fin n → Loc)
    (hidden : P ⊢ᶜ Upper (Atom (fun h => ¬ Reachable ι h d)))
    (allow : F (Heap.cell d .unit)) (only : ∀ h, F h → ∃ u, pt (.loc d) u h) :
    Triple (Resource F P) (Cmd.alloc (val (.loc d)) (val .unit) ;; lib ι) R ↔
      Triple (Resource (fun f => ∃ t, hsep (pt (.loc d) (.loc t)) (pt (.loc t) .unit) f) P)
        (lib ι) R := by
  constructor
  · intro all
    have root : Triple (Resource (pt (.loc d) .unit) P)
        (Cmd.alloc (val (.loc d)) (val .unit) ;; lib ι) R := by
      apply Triple.strengthen all
      apply resource_left
      intro h m
      rw [pt_loc] at m
      rwa [m]
    apply (src.test_supplied ι hidden root).strengthen
    apply resource_left
    rintro _ ⟨t,v⟩
    exact ⟨t,by simp,v⟩
  intro supplied
  have prog : Program (Cmd.alloc (val (.loc d)) (val .unit)) := .alloc (.val _) (.val _)
  refine Triple.bind ?_ supplied
  apply Triple.strengthen _ (resource_left only)
  apply frame_left _ prog
  exact upper_exists fun u => (frame_left_iff prog).mp
    (fun v => allocate_frame (.loc d) u .unit v (.val _) (fun _ _ => rfl))

end
end CSL.Cmd
