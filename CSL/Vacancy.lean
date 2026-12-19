import CSL.Quota

/-! A released signal address can detect a residual allocation. The
waiting code has no address parameter. It may use pointer equality,
keep dangling pointers, branch and call other libraries. -/
namespace CSL.HeapLang
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {i : Value Loc}

/-- Move a finite set off a heap while fixing designated names.
The addresses stored in the heap need not be fresh. -/
private theorem move_off (f : Heap Loc) (xs pinned : List Loc) :
    ∃ s : Renaming Loc, (∀ q ∈ pinned, s.loc q = q) ∧
      ∀ q ∈ xs, q ∉ pinned → f.get (s.loc q) = none := by
  induction xs generalizing pinned with
  | nil => exact ⟨⟨id,fun _ => rfl⟩,fun _ _ => rfl,by simp⟩
  | cons p xs ih =>
    by_cases blocked : p ∈ pinned
    · obtain ⟨s,u,v⟩ := ih pinned
      refine ⟨s,u,?_⟩
      intro q m n
      rcases List.mem_cons.mp m with rfl|h
      · exact (n blocked).elim
      · exact v q h n
    obtain ⟨ys,free⟩ := f.finite
    obtain ⟨r,h⟩ := InfiniteLoc.fresh (p :: xs ++ pinned ++ ys)
    simp only [List.mem_cons,List.mem_append,not_or] at h
    obtain ⟨s,u,v⟩ := ih (p :: r :: pinned)
    have left := u p (by simp)
    have right := u r (by simp)
    let t : Renaming Loc :=
      { loc x := if x = p then r else if x = r then p else s.loc x
        loc_loc x := by
          by_cases a : x = p
          · subst x; simp [h.1.1.1]
          by_cases b : x = r
          · subst x; simp [h.1.1.1]
          have c : s.loc x ≠ p := fun e => a (by rw [← s.loc_loc x,e,left])
          have d : s.loc x ≠ r := fun e => b (by rw [← s.loc_loc x,e,right])
          simp [a,b,c,d] }
    refine ⟨t,?_,?_⟩
    · intro q m
      have qp : q ≠ p := by rintro rfl; exact blocked m
      have qr : q ≠ r := by rintro rfl; exact h.1.2 m
      simp [t,qp,qr,u q (by simp [m])]
    · intro q m n
      by_cases a : q = p
      · subst q; simp [t, free r h.2]
      have mx := (List.mem_cons.mp m).resolve_left a
      have b : q ≠ r := by rintro rfl; exact h.1.1.2 mx
      simpa only [t,ite_eq_right a,ite_eq_right b] using v q mx (by simp [a,b,n])

/-- Reproduce any particular exit, including a fault, on a prescribed
heap without moving one currently unused address. The other residual cells
can also be made to avoid any finite list of names. -/
theorem lift_avoiding (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (f : Heap Loc) (p : Loc) (free : f.get p = none) (avoid : List Loc)
    {a z} (hit : fromInput k (i,Heap.emp) a z) :
    ∃ s : Renaming Loc, s.loc p = p ∧
      fromInput k (i,f) .allFree (z.map (fun y => attach (s.onRow y) f)) ∧
      ∀ y, z = some y → (s.heap y.2).disj f ∧
        ∀ q ∈ avoid, q ≠ p → (s.heap y.2).get q = none := by
  obtain ⟨xs,lift⟩ := (fromInput_prog k).lift_result hit
  obtain ⟨ys,last⟩ := (z.getD (i,Heap.emp)).2.finite
  let guard : Heap Loc :=
    ⟨fun q => if q ∈ avoid ∧ q ≠ p then some .unit else none,
      avoid,fun q no => by simp [no]⟩
  obtain ⟨s,u,v⟩ := move_off (f.join guard) (xs ++ ys) [p]
  have stay := u p (by simp)
  have off (q) (h : q ∈ xs ++ ys) : (f.join guard).get (s.loc q) = none := by
    by_cases e : q = p
    · simp [e,stay,free,guard]
    · exact v q h (by simp [e])
  have spare : ∀ q ∈ xs, (s.heap f).get q = none := by
    intro q h; change (f.get (s.loc q)).map s.act = _
    rw [((Heap.join_none ..).mp (off q (List.mem_append_left _ h))).1]; rfl
  have r := (fromInput_prog k).allFree ((fromInput_rename k s _ _ _).mp (lift _ spare))
  refine ⟨s,stay,?_,?_⟩
  · cases z <;> simpa only [attach,Heap.emp_join,Renaming.onRow,Option.map_some,
      Option.map_none,Renaming.join,Renaming.heap_heap,fixed] using r
  · intro y m
    subst z
    have d : (s.heap y.2).disj (f.join guard) := by
      intro q
      by_cases inRange : s.loc q ∈ ys
      · right; simpa using off _ (List.mem_append_right _ inRange)
      · left; change (y.2.get (s.loc q)).map s.act = _
        rw [show y.2.get (s.loc q) = none from last _ inRange]; rfl
    obtain ⟨l,r⟩ := (Heap.disj_join ..).mp d
    exact ⟨l,fun q h ne => (r q).resolve_right (by simp [guard,h,ne])⟩

theorem lift_at_heap (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (f : Heap Loc) (p : Loc) (free : f.get p = none)
    {a z} (hit : fromInput k (i,Heap.emp) a z) :
    ∃ s : Renaming Loc, s.loc p = p ∧
      fromInput k (i,f) .allFree (z.map (fun y => attach (s.onRow y) f)) ∧
      ∀ y, z = some y → (s.heap y.2).disj f := by
  obtain ⟨s,fixed,run,d⟩ := lift_avoiding k fixed f p free [] hit
  exact ⟨s,fixed,run,fun y m => (d y m).1⟩

/-- The induced local policy can be held fixed while the contents of an
external heap change. The new global policy consults the original cells. -/
private theorem change_contents (a : Allocator Loc) (f g : Heap Loc)
    (same : ∀ q, f.get q = none ↔ g.get q = none) :
    ∃ b : Allocator Loc, b.down f = a.down g := by
  let b : Allocator Loc :=
    { offers := fun h => a.offers (g.join h)
      ready := fun h => a.ready _
      clear := fun _ _ m => ((Heap.join_none ..).mp (a.clear m)).2 }
  have absorb : g.join f = g := by
    apply Heap.ext; intro q
    change (g.get q).or (f.get q) = g.get q
    cases e : g.get q with
    | some _ => rfl
    | none => rw [(same _).mpr e]; rfl
  have fields (u v : Allocator Loc) (e : u.offers = v.offers) : u = v := by
    cases u; cases v; congr
  refine ⟨b,fields _ _ ?_⟩
  funext h
  have d : h.disj f ↔ h.disj g := by simp only [Heap.disj,same]
  by_cases hf : h.disj f
  · have hg := d.mp hf
    rw [b.down_offers hf,a.down_offers hg]
    change a.offers (g.join (h.join f)) = _
    rw [← Heap.join_assoc,Heap.join_comm hg.symm,Heap.join_assoc,absorb]
  · simp only [Allocator.down,ite_eq_right hf,ite_eq_right (mt d.mpr hf)]

private theorem reserve_keys (a : Allocator Loc) (xs : List Loc) :
    ∃ (g : Heap Loc) (b : Allocator Loc),
      (∀ q, g.get q = none ↔ q ∉ xs) ∧
      (∀ s : Renaming Loc, (∀ q ∈ xs, s.loc q = q) → s.heap g = g) ∧
      ∀ (k : Var → Expr Loc) (v : Value Loc), (∀ s : Renaming Loc, s.act v = v) →
        (¬ fromInput k (v,Heap.emp) a none) →
        (¬ fromInput k (v,g) b none) ∧
        ∀ test : Value Loc → Prop, (∀ (s : Renaming Loc) u, test (s.act u) ↔ test u) →
          ((∃ y, fromInput k (v,g) b (some y) ∧ test y.1) ↔
            ∃ y, fromInput k (v,Heap.emp) a (some y) ∧ test y.1) := by
  induction xs with
  | nil =>
    exact ⟨Heap.emp,a,by simp,fun s _ => s.emp,fun _ _ _ safe => ⟨safe,fun _ _ => Iff.rfl⟩⟩
  | cons p xs ih =>
    obtain ⟨g,b,keys,fix,run⟩ := ih
    by_cases mem : p ∈ xs
    · refine ⟨g,b,?_,fun s e => fix s (fun q m => e q (by simp [m])),run⟩
      intro q
      rw [keys,List.mem_cons]
      exact not_congr (or_iff_right_of_imp (by rintro rfl; exact mem)).symm
    obtain ⟨c,next⟩ := reserve_fresh xs p mem .unit b
    refine ⟨g.join (Heap.cell p .unit),c,?_,?_,?_⟩
    · intro q
      by_cases e : q = p
      · subst q; simp [Heap.join_none]
      · simp [Heap.join_none,keys,Heap.cell,Heap.get_other _ _ e,e]
    · intro s m
      rw [s.join,fix s (fun q e => m q (by simp [e])),s.cell,m p (by simp)]
      rfl
    · intro k v fixed safe
      obtain ⟨ok,prior⟩ := run k v fixed safe
      obtain ⟨done,later⟩ := next k (v,g) (fun s m => Prod.ext (fixed s) (fix s m)) ok
      exact ⟨done,fun t u => (later t (fun s _ => u s)).trans (prior t u)⟩

/-- One strategy preserves all renaming-invariant observations of
the return value, for all safe public calls with data inputs. The
external heap can contain arbitrary pointers. No comparison is made
between the complete output heaps, or between two fixed strategies. -/
theorem reserve_observations (a : Allocator Loc) (f : Heap Loc) :
    ∃ b : Allocator Loc, ∀ (k : Var → Expr Loc) (v : Value Loc),
      (∀ s : Renaming Loc, s.act v = v) →
      (∀ a, ¬ fromInput k (v,Heap.emp) a none) →
      ∀ test : Value Loc → Prop, (∀ (s : Renaming Loc) u, test (s.act u) ↔ test u) →
        ((∃ y, fromInput k (v,f) b (some y) ∧ test y.1) ↔
          ∃ y, fromInput k (v,Heap.emp) a (some y) ∧ test y.1) := by
  obtain ⟨xs,free⟩ := f.finite
  obtain ⟨g,b,keys,_,matchAll⟩ := reserve_keys a (xs.filter fun q => (f.get q).isSome)
  have same (q) : f.get q = none ↔ g.get q = none := by
    rw [keys,List.mem_filter]
    by_cases h : q ∈ xs
    · cases f.get q <;> simp [h]
    · simp [free q h,h]
  obtain ⟨c,eq⟩ := change_contents b f g same
  refine ⟨c,fun k v fixed safe test inv => ?_⟩
  have old := (fromInput_prog k).simulates b (v,Heap.emp) g (Heap.emp_disj _) (safe _)
  have new := (fromInput_prog k).simulates c (v,Heap.emp) f (Heap.emp_disj _) (safe _)
  simp only [eq,attach,Heap.emp_join] at old new
  apply Iff.trans _ ((matchAll k v fixed (safe _)).2 test inv)
  constructor
  · rintro ⟨y,hit,t⟩
    obtain ⟨u,run,e⟩ := new.2 hit
    cases Option.some.inj e
    exact ⟨_,(old.1 run).2,t⟩
  · rintro ⟨y,hit,t⟩
    obtain ⟨u,run,e⟩ := old.2 hit
    cases Option.some.inj e
    exact ⟨_,(new.1 run).2,t⟩

/-- Transport a wholly silent policy to an arbitrary finite heap.
Only safety on the bare input is assumed. Pointers stored in the
external heap may alias one another or point outside it. -/
theorem silent_with_heap (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (safe : ∀ a, ¬ fromInput k (i,Heap.emp) a none)
    (f : Heap Loc) {a : Allocator Loc} (silent : ∀ z, ¬ fromInput k (i,Heap.emp) a z) :
    ∃ b : Allocator Loc, ∀ z, ¬ fromInput k (i,f) b z := by
  obtain ⟨b,agree⟩ := reserve_observations a f
  have sim := (fromInput_prog k).simulates b (i,Heap.emp) f (Heap.emp_disj _) (safe _)
  refine ⟨b,?_⟩
  rintro (_|y) hit
  · apply sim.safe
    simpa only [attach,Heap.emp_join] using hit
  obtain ⟨_,run,_⟩ := (agree k i fixed safe (fun _ => True)
    (fun _ _ => Iff.rfl)).mp ⟨y,hit,trivial⟩
  exact silent _ run

/-- The vacancy test is expressible by the existing heap assertions. -/
theorem vacant_iff (p : Loc) (h : Heap Loc) :
    h.get p = none ↔ ¬ ∃ w, hsep (pt (.loc p) w) (fun _ => True) h := by
  constructor
  · rintro empty ⟨w,l,r,_,rfl,⟨q,e,rfl⟩,_⟩
    cases Value.loc.inj e
    rw [Heap.join_owned (Heap.get_cell ..)] at empty
    contradiction
  · intro no
    cases e : h.get p with
    | none => rfl
    | some w =>
      refine (no ⟨w,Heap.cell p w,h.put p none,
        (Heap.emp_disj _).put (Heap.get_put ..) _,?_,⟨p,rfl,rfl⟩,trivial⟩).elim
      rw [Heap.cell,← Heap.put_join (Heap.get_put ..),Heap.emp_join,Heap.put_put,Heap.put_same e]

/-- When the private safety bound is known, any productive continuation
test suffices to certify bare progress. -/
theorem progress_without_heap (k : Var → Expr Loc)
    (fixed : ∀ s : Renaming Loc, s.act i = i)
    {h : Heap Loc} {c : Comp Loc} {Q : Ctx Loc} {φ : Value Loc → HProp Loc}
    (bound : BoundedBy (AtRow (i,Heap.emp)) (fromInput k) φ)
    (test : Triple (AtRow (i,h)) (fromInput k ;; c) Q) :
    Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom φ)) := by
  apply bound.triple
  intro X r hx hr
  obtain ⟨a,ha⟩ := origin hx ((hr (i,Heap.emp)).mpr rfl)
  have bare (b) (z) := bound hr ((hr (i,Heap.emp)).mpr rfl) b z
  have safe (b) : ¬ fromInput k (i,Heap.emp) b none := by
    intro bad
    obtain ⟨_,impossible,_⟩ := bare b _ bad
    contradiction
  apply Classical.byContradiction
  intro no
  have silent : ∀ z, ¬ fromInput k (i,Heap.emp) a z := by
    intro z hit
    obtain ⟨y,rfl,_⟩ := bare a z hit
    exact no ⟨y,a,step.mpr ⟨_,ha,hit⟩⟩
  obtain ⟨b,absent⟩ := silent_with_heap k fixed safe h silent
  obtain ⟨y,out⟩ := test.reach.progress (x := (i,h)) b (fun _ => Iff.rfl)
  exact absent _ out

section
variable {c : Comp Loc} {v : Value Loc} {k : Var → Expr Loc} {p : Loc} {h : Heap Loc}

private theorem set_input (c : Comp Loc) (v : Value Loc) (x : Row Loc) :
    (constVal v ;; c) x = c (v,x.2) := by
  change (pure (v,x.2) >>= c) = _
  rw [pure_bind]

/-- Any particular fault of the continuation needs only finitely many
locations. Move a return of the first call out of their way. -/
private theorem tail_safe (fixed : ∀ s : Renaming Loc, s.act i = i)
    (hc : Prog c) {y : Row Loc} {a : Allocator Loc}
    (live : fromInput k (i,Heap.emp) a (some y))
    (ok : ¬ (fromInput k ;; (constVal v ;; c)) (i,h) .allFree none) :
    ∀ b, ¬ c (v,h) b none := by
  intro b bad
  obtain ⟨xs,lift⟩ := hc.lift_result bad
  obtain ⟨ys,blank⟩ := h.finite
  obtain ⟨r,spare⟩ := InfiniteLoc.fresh (xs ++ ys)
  simp only [List.mem_append,not_or] at spare
  obtain ⟨s,_,run,d⟩ := lift_avoiding k fixed h r (blank _ spare.2) xs live
  obtain ⟨sep,off⟩ := d y rfl
  apply ok
  refine seq_fault.mpr (.inr ⟨_,run,?_⟩)
  rw [set_input]
  change c (v,(s.heap y.2).join h) .allFree none
  rw [Heap.join_comm sep]
  exact lift (s.heap y.2) (fun q m => off q m (by rintro rfl; exact spare.1 m))

/-- Keep the watched cell occupied while finding a successful tail.
First lift a successful *whole* run, then remove the unknown residual
of the first call by the two local simulations. -/
private theorem tail_live (hc : Prog c) (free : h.get p = none)
    (first : ∀ a, ¬ fromInput k (i,Heap.emp) a none)
    (last : ∀ a, ¬ c (v,h) a none)
    {Q : Ctx Loc} (test : Triple (AtRow (i,h)) (fromInput k ;; (constVal v ;; c)) Q) :
    ∃ y, c (v,h.join (Heap.cell p .unit)) .allFree (some y) := by
  let slot := Heap.cell p Value.unit
  have blank : h.disj slot := ((Heap.emp_disj h).put free _).symm
  obtain ⟨r,m,_⟩ := test.test (Allocator.allFree.down slot) _ (fun _ => Iff.rfl)
  obtain ⟨y,hy⟩ := r.live
  have prog := Prog.seq (fromInput_prog k) (.seq (.constVal v) hc)
  have full := ((prog.simulates .allFree (i,h) slot blank m.safe).1 ((m.mem y).mpr hy)).2
  obtain ⟨t,run,out⟩ := seq_normal.mp full
  have recover := (fromInput_prog k).simulates .allFree (i,Heap.emp) (h.join slot)
    (Heap.emp_disj _) (first _)
  simp only [attach,Heap.emp_join] at recover
  obtain ⟨u,localRun,eq⟩ := recover.2 run
  have e := Option.some.inj eq
  subst t
  have disj := (recover.1 localRun).1.symm
  have clear := (hc.simulates (Allocator.allFree.down u.2) (v,h) slot blank (last _)).safe
  have back := hc.simulates .allFree (v,h.join slot) u.2 disj clear
  rw [set_input] at out
  change c (v,u.2.join (h.join slot)) .allFree _ at out
  rw [Heap.join_comm disj.symm] at out
  obtain ⟨l,done,_⟩ := back.2 out
  exact ⟨l,hc.allFree done⟩

/-- A normal run beside the watched cell can be replayed beside any
residual that owns it and avoids finitely many other names. The cell
contents can change. We never give a private address to the client. -/
private theorem replay_beside (hc : Prog c) (safe : ∀ a, ¬ c (v,h) a none)
    {y : Row Loc} (live : c (v,h.join (Heap.cell p .unit)) .allFree (some y)) :
    ∃ xs : List Loc, ∀ g : Heap Loc, h.disj g → g.get p ≠ none →
      (∀ q ∈ xs, q ≠ p → g.get q = none) →
      ∃ z, c (v,h.join g) .allFree (some z) ∧ z.2.get p ≠ none := by
  obtain ⟨xs,lift⟩ := hc.lift_result live
  refine ⟨xs,?_⟩
  intro g d held clear
  let f := (Heap.cell p .unit).join (g.put p none)
  have same (q) : g.get q = none ↔ f.get q = none := by
    by_cases e : q = p
    · subst q; simp [f,held]
    · simp [f,Heap.cell,Heap.get_other _ _ e]
  have old := hc.simulates .allFree (v,h) f
    (fun q => (d q).imp_right (same q).mp) (safe _)
  obtain ⟨b,eq⟩ := change_contents .allFree g f same
  have new := hc.simulates b (v,h) g d (safe _)
  rw [eq] at new
  have frame : ∀ q ∈ xs, (g.put p none).get q = none := by
    intro q m
    by_cases e : q = p
    · subst q; exact Heap.get_put ..
    · rw [Heap.get_other _ _ e,clear q m e]
  have out := lift _ frame
  simp only [attach,Heap.join_assoc,Option.map_some] at out
  obtain ⟨u,r,_⟩ := old.2 out
  refine ⟨_,hc.allFree (new.1 r).2,?_⟩
  exact fun empty => held ((Heap.join_none ..).mp empty).2

/-- A nonempty residual would give a successful output owning p. -/
private theorem no_residual (fixed : ∀ s : Renaming Loc, s.act i = i)
    (hc : Prog c) (free : h.get p = none)
    (first : ∀ a, ¬ fromInput k (i,Heap.emp) a none)
    (test : Triple (AtRow (i,h)) (fromInput k ;; (constVal v ;; c))
      (Upper (Atom fun _ g => g.get p = none)))
    {y : Row Loc} (run : fromInput k (i,Heap.emp) .allFree (some y)) :
    y.2 = Heap.emp := by
  obtain ⟨_,m,q⟩ := test.test .allFree _ (fun _ => Iff.rfl)
  have last := tail_safe fixed hc run m.safe
  obtain ⟨_,live⟩ := tail_live hc free first last test
  obtain ⟨xs,replay⟩ := replay_beside hc last live
  apply Heap.ext; intro r
  change y.2.get r = none
  apply Classical.byContradiction; intro owned
  let τ := swap r p
  have renamed : fromInput k (i,Heap.emp) .allFree (some (τ.onRow y)) := by
    have u := (fromInput_prog k).allFree ((fromInput_rename k τ _ _ _).mp run)
    simpa only [Renaming.onRow,fixed,Renaming.emp,Option.map_some] using u
  obtain ⟨σ,stay,hit,d⟩ := lift_avoiding k fixed h p free xs renamed
  let g := σ.heap (τ.heap y.2)
  have name : σ.loc (τ.loc r) = p := by rw [show τ.loc r = p from swap_left ..,stay]
  have held : g.get p ≠ none := by
    unfold g
    rw [← name,σ.get,τ.get]
    cases e : y.2.get r with
    | none => exact (owned e).elim
    | some w => simp
  obtain ⟨sep,off⟩ := d _ rfl
  obtain ⟨z,done,used⟩ := replay g sep.symm held off
  apply (used ?_).elim
  apply upper_atom.mp q
  apply (m.mem _).mp
  refine seq_normal.mpr ⟨_,hit,?_⟩
  rw [set_input]
  change c (v,g.join h) .allFree _
  rw [Heap.join_comm (show g.disj h from sep)]
  exact done

end

/-- The continuation need only be constructible. Its safety and a
suitable progress witness follow from the test of the composite. -/
theorem recover_discard (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    {h : Heap Loc} {p : Loc} {v : Value Loc} {c : Comp Loc}
    (free : h.get p = none) (hc : Prog c)
    (test : Triple (AtRow (i,h)) (fromInput k ;; constVal v ;; c)
      (Upper (Atom fun _ g => g.get p = none))) :
    Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom fun _ => emp)) := by
  rw [seq_assoc] at test
  have first (a) : ¬ fromInput k (i,Heap.emp) a none := by
    intro run
    obtain ⟨_,m,_⟩ := test.test .allFree _ (fun _ => Iff.rfl)
    obtain ⟨_,_,bad,_⟩ := lift_at_heap k fixed h p free run
    exact m.safe (seq_fault.mpr (.inl bad))
  have bound : BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun _ => emp) := by
    rw [(fromInput_prog k).bound_at]
    rintro (_ | y) run
    · exact (first _ run).elim
    · exact ⟨y,rfl,no_residual fixed hc free first test run⟩
  exact progress_without_heap k fixed bound test

/-- Exposing the watched address changes the result. The library can
selectively release just that address, leaking every other allocation. -/
theorem disclosed_slot (p : Loc) :
    let call := fromInput (fun r =>
      [heap| let: q := ref #() in if: q = r then Free q else #()])
    Triple (AtRow (.loc p,Heap.emp)) (call ;; constVal .unit ;; constVal .unit)
        (Upper (Atom fun _ h => h.get p = none)) ∧
      ¬ Triple (AtRow (.loc p,Heap.emp)) call (Upper (Atom fun _ => emp)) := by
  intro call
  let after (q : Value Loc) : Comp Loc :=
    if q = .loc p then CSL.free q else constVal .unit
  have code (a : Allocator Loc) (z) :
      call (.loc p,Heap.emp) a z ↔
        (alloc .unit ;; input after) (.loc p,Heap.emp) a z := by
    change (Raw.letIn (Raw.ref (Raw.val .unit)) fun q =>
      Raw.ifThenElse (Raw.equal (Raw.val q) (Raw.val (.loc p)))
        (Raw.release (Raw.val q)) (Raw.val .unit)).run _ _ _ ↔ _
    rw [Raw.let_run,Raw.ref_val]
    have eq (q : Value Loc) :
        (Raw.ifThenElse (Raw.equal (Raw.val q) (Raw.val (.loc p)))
          (Raw.release (Raw.val q)) (Raw.val .unit)).run = after q := by
      rw [Raw.equal,Raw.binary_val,Raw.if_bool]
      by_cases e : q = .loc p <;> simp [after,e] <;> rfl
    simp only [eq]
  constructor
  · have next : Triple (Upper (Atom fun _ h => h.get p = none)) (constVal .unit)
        (Upper (Atom fun _ h => h.get p = none)) := by
      apply Triple.rows
      exact fun x h => (Triple.const x _).eachOut h
    refine Triple.bind (Triple.bind ?_ next) next
    have t : Triple (AtRow (.loc p,Heap.emp)) (alloc .unit ;; input after)
        (Upper (Atom fun _ h => h.get p = none)) := by
      apply (Triple.alloc _ _).bind
      apply Triple.rows
      rintro ⟨v,h⟩ ⟨q,hq,hh⟩
      change v = .loc q at hq
      change h = Heap.cell q .unit at hh
      subst v h
      apply Triple.dispatch
      by_cases e : q = p
      · subst q
        have free := Triple.free (.loc p) .unit (.loc p)
        rw [atom_cell,unit_emp] at free
        rw [show after (.loc p) = CSL.free (.loc p) by simp [after]]
        exact free.eachOut rfl
      · rw [show after (.loc q) = constVal .unit by simp [after,e]]
        exact (Triple.const _ _).eachOut (Heap.get_other Heap.emp _ (Ne.symm e))
    apply t.congr
    intro r h x hx
    have eq : x = (.loc p,Heap.emp) := (h x).mp hx
    subst x; funext a z
    exact propext (code a z).symm
  · intro t
    obtain ⟨q,ne⟩ := InfiniteLoc.fresh [p]
    simp only [List.mem_singleton] at ne
    obtain ⟨r,m,b⟩ := t.test .allFree _ (fun _ => Iff.rfl)
    have out : r.has (.unit,Heap.cell q .unit) := by
      apply (m.mem _).mp
      rw [code,seq_normal]
      refine ⟨(.loc q,Heap.cell q .unit),⟨q,rfl,rfl⟩,?_⟩
      change after (.loc q) (.loc q,Heap.cell q .unit) .allFree (some (.unit,Heap.cell q .unit))
      rw [show after (.loc q) = constVal .unit by simp [after,ne]]
      rfl
    have u : Heap.cell q .unit = Heap.emp := upper_atom.mp b out
    have e := Heap.get_cell q Value.unit
    rw [u,Heap.get_emp] at e; contradiction

end
end CSL.HeapLang
