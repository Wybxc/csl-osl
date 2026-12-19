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
heap without moving one currently unused address. -/
theorem lift_at_heap (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (f : Heap Loc) (p : Loc) (free : f.get p = none)
    {a z} (hit : fromInput k (i,Heap.emp) a z) :
    ∃ s : Renaming Loc, s.loc p = p ∧
      fromInput k (i,f) .allFree (z.map (fun y => attach (s.onRow y) f)) ∧
      ∀ y, z = some y → (s.heap y.2).disj f := by
  obtain ⟨xs,lift⟩ := (fromInput_prog k).lift_result hit
  obtain ⟨ys,last⟩ := (z.getD (i,Heap.emp)).2.finite
  obtain ⟨s,u,v⟩ := move_off f (xs ++ ys) [p]
  have stay := u p (by simp)
  have off (q) (h : q ∈ xs ++ ys) : f.get (s.loc q) = none := by
    by_cases e : q = p
    · rw [e,stay,free]
    · exact v q h (by simp [e])
  have spare : ∀ q ∈ xs, (s.heap f).get q = none := by
    intro q h; change (f.get (s.loc q)).map s.act = _
    rw [off q (List.mem_append_left _ h)]; rfl
  have r := (fromInput_prog k).allFree ((fromInput_rename k s _ _ _).mp (lift _ spare))
  refine ⟨s,stay,?_,?_⟩
  · cases z <;> simpa only [attach,Heap.emp_join,Renaming.onRow,Option.map_some,
      Option.map_none,Renaming.join,Renaming.heap_heap,fixed] using r
  · intro y m q
    subst z
    by_cases inRange : s.loc q ∈ ys
    · right; simpa using off _ (List.mem_append_right _ inRange)
    · left; change (y.2.get (s.loc q)).map s.act = _
      rw [show y.2.get (s.loc q) = none from last _ inRange]; rfl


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

private theorem silent_keys (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    {a : Allocator Loc} (silent : ∀ z, ¬ fromInput k (i,Heap.emp) a z) (xs : List Loc) :
    ∃ (g : Heap Loc) (b : Allocator Loc),
      (∀ q, g.get q = none ↔ q ∉ xs) ∧
      (∀ s : Renaming Loc, (∀ q ∈ xs, s.loc q = q) → s.heap g = g) ∧
      ∀ z, ¬ fromInput k (i,g) b z := by
  induction xs with
  | nil => exact ⟨Heap.emp,a,by simp,fun s _ => s.emp,silent⟩
  | cons p xs ih =>
    obtain ⟨g,b,keys,fix,no⟩ := ih
    by_cases mem : p ∈ xs
    · refine ⟨g,b,?_,fun s e => fix s (fun q m => e q (by simp [m])),no⟩
      intro q
      rw [keys,List.mem_cons]
      exact not_congr (or_iff_right_of_imp (by rintro rfl; exact mem)).symm
    obtain ⟨c,absent⟩ := silent_with_fresh k (i,g) xs
      (fun s m => Prod.ext (fixed s) (fix s m)) p mem .unit no
    refine ⟨g.join (Heap.cell p .unit),c,?_,?_,absent⟩
    · intro q
      by_cases e : q = p
      · subst q; simp [Heap.join_none]
      · simp [Heap.join_none,keys,Heap.cell,Heap.get_other _ _ e,e]
    · intro s m
      rw [s.join,fix s (fun q e => m q (by simp [e])),s.cell,m p (by simp)]
      rfl

/-- Transport a wholly silent policy to an arbitrary finite heap.
Only safety on the bare input is assumed. Pointers stored in the
external heap may alias one another or point outside it. -/
theorem silent_with_heap (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (safe : ∀ a, ¬ fromInput k (i,Heap.emp) a none)
    (f : Heap Loc) {a : Allocator Loc} (silent : ∀ z, ¬ fromInput k (i,Heap.emp) a z) :
    ∃ b : Allocator Loc, ∀ z, ¬ fromInput k (i,f) b z := by
  obtain ⟨xs,free⟩ := f.finite
  obtain ⟨g,b,keys,_,no⟩ := silent_keys k fixed silent (xs.filter fun q => (f.get q).isSome)
  have same (q) : f.get q = none ↔ g.get q = none := by
    rw [keys,List.mem_filter]
    by_cases h : q ∈ xs
    · cases f.get q <;> simp [h]
    · simp [free q h,h]
  obtain ⟨c,eq⟩ := change_contents b f g same
  have old := (fromInput_prog k).simulates b (i,Heap.emp) g (Heap.emp_disj _) (safe _)
  have new := (fromInput_prog k).simulates c (i,Heap.emp) f (Heap.emp_disj _) (safe _)
  simp only [eq,attach,Heap.emp_join] at old new
  refine ⟨c,fun z hit => ?_⟩
  obtain ⟨y,hy,_⟩ := new.2 hit
  exact no _ (old.1 hy).2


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

/-- The client may test just one absent location. The continuation needs
some valid contract at the chosen input, not an exact description of its
outcomes. Its progress prevents it from masking an earlier leak. -/
theorem recover_discard (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    {h : Heap Loc} {p : Loc} {v : Value Loc} {c : Comp Loc} {Q : Ctx Loc}
    (free : h.get p = none) (hc : Prog c) (post : Triple (AtRow (v,h)) c Q)
    (test : Triple (AtRow (i,h)) (fromInput k ;; constVal v ;; c)
      (Upper (Atom fun _ g => g.get p = none))) :
    Triple (AtRow (i,Heap.emp)) (fromInput k) (Upper (Atom fun _ => emp)) := by
  rw [seq_assoc] at test
  obtain ⟨s,m,q⟩ := test.test .allFree _ (fun _ => Iff.rfl)
  have bound : BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun _ => emp) := by
    rw [(fromInput_prog k).bound_at]
    intro z run
    cases z with
    | none =>
      obtain ⟨_,_,bad,_⟩ := lift_at_heap k fixed h p free run
      exact (m.safe (seq_fault.mpr (.inl bad))).elim
    | some y =>
      refine ⟨y,rfl,?_⟩
      change y.2 = Heap.emp
      apply Heap.ext; intro r
      change y.2.get r = none
      apply Classical.byContradiction; intro owned
      let τ := swap r p
      have renamed : fromInput k (i,Heap.emp) .allFree (some (τ.onRow y)) := by
        have u := (fromInput_prog k).allFree ((fromInput_rename k τ _ _ _).mp run)
        simpa only [Renaming.onRow,fixed,Renaming.emp,Option.map_some] using u
      obtain ⟨σ,stay,hit,d⟩ := lift_at_heap k fixed h p free renamed
      let x := σ.onRow (τ.onRow y)
      have sep : h.disj x.2 := (d _ rfl).symm
      have start : fromInput k (i,h) .allFree (some (attach (x.1,h) x.2)) := by
        change fromInput k (i,h) .allFree (some (x.1,x.2.join h)) at hit
        rw [Heap.join_comm sep.symm] at hit
        exact hit
      obtain ⟨u,g,_⟩ := ((Triple.const (x.1,h) v).bind post).test
        (Allocator.allFree.down x.2) _ (fun _ => Iff.rfl)
      have sim := (Prog.seq (.constVal v) hc).simulates .allFree (x.1,h) x.2 sep g.safe
      obtain ⟨l,o⟩ := u.live
      have last := (sim.1 ((g.mem l).mpr o)).2
      have clear : (l.2.join x.2).get p = none :=
        upper_atom.mp q ((m.mem _).mp (seq_normal.mpr ⟨_,start,last⟩))
      have vanish := ((Heap.join_none ..).mp clear).2
      have name : σ.loc (τ.loc r) = p := by rw [show τ.loc r = p from swap_left ..,stay]
      change (σ.heap (τ.heap y.2)).get p = none at vanish
      rw [← name,σ.get,τ.get] at vanish
      cases e : y.2.get r with
      | none => exact owned e
      | some w => rw [e] at vanish; contradiction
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
