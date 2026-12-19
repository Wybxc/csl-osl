import CSL.CommandAllocation

/-! Releasing a cell removes that cell, and need not erase the pointer
in the output slot. The evaluation lemma keeps the original policy. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {F : HProp Loc}

/-- A singleton cannot be added at a non-address or an occupied
address. Its proposed payload plays no role. -/
theorem wand_pt_false (x v : Value Loc) (h : Heap Loc) :
    wand (pt x v) (fun _ => False) h ↔ ∀ ⦃p⦄, x = .loc p → h.get p ≠ none := by
  constructor
  · rintro bad p rfl missing
    apply bad (Heap.cell p v) _ (by simp)
    exact ((Heap.emp_disj h).put missing (some v)).symm
  · rintro k _ d ⟨p,rfl,rfl⟩
    exact k rfl ((d p).resolve_right (by simp))

/-- Exact disposal keeps exactly the possible remainders. -/
theorem dispose (p w : Value Loc) (F : HProp Loc) :
    Triple (Atom (hsep (pt p w) F)) [cmd| free(p)]
      (Atom (fun f => F f ∧ ¬ wand (pt p w) (fun _ => False) f)) := by
  by_cases a : ∃ q, p = .loc q
  · obtain ⟨q,rfl⟩ := a
    apply Triple.image (fun h => h.put q none)
    · intro r b h m _ _
      have v : h.get q = some w := load_cell ((b h).mp m)
      simp [free,slot_val q v]
    · intro r b f
      constructor
      · rintro ⟨x,u,rfl⟩
        obtain ⟨g,d,t,rfl⟩ := (cell_split q).mp ((b x).mp u)
        simp only [Heap.put_put,Heap.put_same d]
        exact ⟨t,fun bad => (wand_pt_false _ _ _).mp bad rfl d⟩
      · rintro ⟨m,n⟩
        have d : f.get q = none := by
          apply Classical.byContradiction
          intro k
          apply n
          apply (wand_pt_false _ _ _).mpr
          intro p e
          cases Value.loc.inj e
          exact k
        exact ⟨f.put q (some w),(b _).mpr ((cell_split q).mpr ⟨f,d,m,rfl⟩),
          by simp only [Heap.put_put,Heap.put_same d]⟩
  · rintro X ⟨r,_,b⟩
    obtain ⟨h,m⟩ := r.live
    obtain ⟨_,_,_,_,g,_⟩ := (b h).mp m
    exact (a (pt_address g)).elim

/-- The slot retains a pointer to a released cell. -/
def probe (p : Value Loc) : Cmd Loc := [cmd| *p := alloc(#()) ;; free(*p)]

theorem probe_program (p : Value Loc) : Program (probe p) :=
  .seq (.alloc (.val _) (.val _)) (.free (.load (.val _)))

/-- The previous payload of the temporary cell does not matter.
Releasing it keeps the dangling pointer in the slot. -/
theorem free_temp {p b : Loc} {h : Heap Loc} {w : Value Loc} (ne : b ≠ p)
    (fresh : h.get b = none) (a : Allocator Loc) (z) :
    free (load (val (.loc p))) ((h.put b (some w)).put p (some (.loc b))) a z ↔
      z = some (h.put p (some (.loc b))) := by
  let g := (h.put b (some w)).put p (some (.loc b))
  have loadB : load (val (.loc p)) g = some (.loc b) := Heap.get_put ..
  have ok : g.get b = some w := (Heap.get_other _ _ ne).trans (Heap.get_put ..)
  have e : g.put b none = h.put p (some (.loc b)) := by
    apply Heap.ext; intro j
    by_cases l : j = b
    · subst j; rw [Heap.get_put,Heap.get_other _ _ ne,fresh]
    rw [Heap.get_other _ _ l]
    by_cases t : j = p
    · subst j; exact (Heap.get_put ..).trans (Heap.get_put ..).symm
    simp only [g,Heap.get_other _ _ t,Heap.get_other _ _ l]
  change free _ g a z ↔ _
  simp [free,slot,loadB,ok,e]

/-- Once the allocated cell is released, any successfully evaluated
initializer gives the very same dangling addresses under each policy. -/
theorem alloc_free_eval {p : Loc} {h : Heap Loc} {w : Value Loc} (old : h.get p = some w)
    {e : Expr Loc} {v : Value Loc} (read : e h = some v) (a : Allocator Loc) (z) :
    (alloc (val (.loc p)) e ;; free (load (val (.loc p)))) h a z ↔
      ∃ b, a.offers h b ∧ z = some (h.put p (some (.loc b))) := by
  have pop (b) (m : a.offers h b) :
      let g := (h.put b (some v)).put p (some (.loc b))
      free (load (val (.loc p))) g a z ↔ z = some (h.put p (some (.loc b))) := by
    intro g
    have ne : b ≠ p := by
      rintro rfl
      exact (by simpa [old] using a.clear m)
    exact free_temp ne (a.clear m) a z
  rw [seq,extend_apply,Outcome.bind_mem]
  simp only [alloc,read,slot_val p old]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨b,u,t⟩,v⟩)
    · contradiction
    · cases Option.some.inj t
      exact ⟨b,u,(pop b u).mp v⟩
  · rintro ⟨b,u,t⟩
    exact .inr ⟨_,⟨b,u,rfl⟩,(pop b u).mpr t⟩

theorem probe_eval {p : Loc} {h : Heap Loc} {w : Value Loc} (old : h.get p = some w)
    (a : Allocator Loc) (z) :
    probe (.loc p) h a z ↔ ∃ b, a.offers h b ∧ z = some (h.put p (some (.loc b))) :=
  alloc_free_eval old (e := val .unit) rfl a z

/-- For an upper bound, impossible remainders need not be described. -/
theorem dispose_upper (p w : Value Loc) (F : HProp Loc) :
    Triple (Upper (Atom (hsep (pt p w) F))) [cmd| free(p)] (Upper (Atom F)) := by
  apply each
  intro h m a
  have valid : ∃ q, p = .loc q := by
    obtain ⟨_,_,_,_,k,_⟩ := m
    exact pt_address k
  obtain ⟨q,rfl⟩ := valid
  have v : h.get q = some w := load_cell m
  obtain ⟨g,d,t,rfl⟩ := (cell_split q).mp m
  simp only [free,slot_val q v,Option.map_some,Heap.put_put,Heap.put_same d]
  exact ⟨by simp,⟨g,rfl⟩,fun _ k => Option.some.inj k ▸ t⟩

theorem probe_cell (p : Loc) (w : Value Loc) (a : Allocator Loc) (z) :
    probe (.loc p) (Heap.cell p w) a z ↔
      ∃ b, a.offers (Heap.cell p w) b ∧ z = some (Heap.cell p (.loc b)) := by
  rw [probe_eval (Heap.get_cell ..)]
  simp only [Heap.cell,Heap.put_put]

theorem probe_prefer {p b : Loc} (ne : p ≠ b) (w : Value Loc) (z) :
    probe (.loc p) (Heap.cell p w) (prefer (fun _ => b)) z ↔
      z = some (Heap.cell p (.loc b)) := by
  have clear : (Heap.cell p w).get b = none := Heap.get_other _ _ ne.symm
  rw [probe_cell]
  simp only [prefer_free (pick := fun _ => b) clear,exists_eq_left]

/-- Dropping the guard on the exact remainder would require an
unreachable occupied heap in the output. -/
theorem dispose_unrestricted_fails (p : Loc) (w : Value Loc) :
    let x := Value.loc p
    let B : HProp Loc := fun f => emp f ∨ pt x w f
    ¬ Triple (Atom (hsep (pt x w) B)) [cmd| free(x)] (Atom B) := by
  intro x B t
  let g := Heap.cell p w
  have pre : Atom (hsep (pt x w) B) (Group.one g) := by
    intro h
    rw [cell_split p]
    constructor
    · rintro rfl
      exact ⟨Heap.emp,rfl,.inl rfl,rfl⟩
    · rintro ⟨f,d,(e|e),rfl⟩
      · change f = Heap.emp at e
        subst f
        rfl
      · rw [pt_loc] at e
        simp [e] at d
  have out (z) : free (val x) g .allFree z ↔ z = some Heap.emp := by
    simp only [x,g,free,slot_val p (Heap.get_cell p w)]
    simp [Heap.cell,Heap.put_same (Heap.get_emp p)]
  have k := t.force .allFree pre out
  have bad : g = Heap.emp := (k g).mpr (.inr (by simp [x,g]))
  simpa [g] using congrArg (fun h => h.get p) bad

/-- No address freshness or identity guarantee is needed by the client. -/
theorem probe_slot (x w : Value Loc) :
    Triple (Atom (pt x w)) (probe x) (Upper (Atom (fun h => ∃ v, pt x v h))) := by
  apply Triple.strengthen (P := Upper (Atom (pt x w))) _ (fun r m => ⟨r,fun _ t => t,m⟩)
  apply each
  rintro _ ⟨p,rfl,rfl⟩ a
  obtain ⟨b,t⟩ := a.ready (Heap.cell p w)
  refine ⟨by simp [probe_cell],⟨_,(probe_cell _ _ a _).mpr ⟨b,t,rfl⟩⟩,?_⟩
  intro g i
  obtain ⟨v,_,u⟩ := (probe_cell _ _ _ _).mp i
  exact ⟨.loc v,p,rfl,Option.some.inj u⟩

/-- Any nonempty group of single slots is collapsed to one heap. -/
theorem overwrite (x v : Value Loc) :
    Triple (Upper (Atom (fun h => ∃ w, pt x w h))) [cmd| *x := v] (Atom (pt x v)) := by
  rintro X ⟨r,m,k⟩
  obtain ⟨h,i⟩ := r.live
  obtain ⟨_,p,rfl,_⟩ := upper_atom.mp k i
  have t : Triple (Upper (Atom (fun h => ∃ w, pt (.loc p) w h)))
      [cmd| *#(Value.loc p) := v] (Atom (pt (.loc p) v)) := by
    apply Triple.image (fun _ => Heap.cell p v)
    · intro u b g l a z
      obtain ⟨w,t⟩ := upper_atom.mp b l
      rw [pt_loc] at t
      subst g
      simp only [store,slot_val p (Heap.get_cell p w),val]
      simp [Heap.cell]
    · intro u _
      obtain ⟨g,t⟩ := u.live
      rw [pt_loc,atom_one]
      apply Group.ext
      exact fun _ => ⟨by rintro ⟨_,_,e⟩; exact e,fun e => ⟨g,t,e⟩⟩
  exact t.run m k

/-- Free, then also overwrite the remaining pointer. Arbitrary framed
groups now have a full product with the local result. -/
theorem release_and_clear (x w : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Atom (pt x w)) R) [cmd| {probe x} ;; *x := #()]
      (Sep (Atom (pt x .unit)) R) :=
  independent ((probe_slot x w).bind (overwrite x .unit))
    (.seq (probe_program x) (.store (.val _) (.val _))) (tight_atom _) R

/-- A fixed cell crossed with the actual background group. -/
theorem sep_cell_image (p : Loc) (w : Value Loc) (T : Group (Heap Loc))
    (d : ∀ f, T.has f → (Heap.cell p w).disj f) :
    Sep (Atom (pt (.loc p) w)) (· = T) (T.image (Heap.cell p w).join) := by
  refine ⟨Group.one (Heap.cell p w),T,by rw [pt_loc,atom_one],rfl,?_,?_⟩
  · rintro _ rfl; exact d
  intro g
  constructor
  · rintro ⟨u,m,rfl⟩
    exact ⟨_,u,d u m,rfl,rfl,m⟩
  · rintro ⟨_,u,_,rfl,rfl,m⟩
    exact ⟨u,m,rfl⟩

/-- If the slot reports absence of the background cell on every exit,
there is no nonempty local contribution common to the two backgrounds.
This argument quantifies over all decompositions of visible heaps. -/
theorem marker_no_common {p b : Loc} (pb : p ≠ b) (w mark : Value Loc)
    (c : Cmd Loc) (a : Allocator Loc) (Q : HCtx Loc)
    (report : ∀ l, l = Heap.emp ∨ l = Heap.cell b (.bool true) → ∀ g,
      c ((Heap.cell p w).join l) a (some g) →
      (g.get b = none ↔ g.get p = some mark)) :
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell b (.bool true)))
    ¬ Triple (Sep (Atom (pt (.loc p) w)) (· = T)) c (Lower (Sep Q (· = T))) := by
  intro T t
  let f := Heap.cell b (.bool true)
  have input := sep_cell_image p w T (by
    rintro _ (rfl|rfl)
    · exact Heap.disj_emp _
    · exact cell_disjoint pb _ _)
  obtain ⟨s,e,v,sub,u,_,_,rfl,cross,full⟩ := t.run (fixed_sees a _) input
  have identifies (g) (k : s.has g) : g.get b = none ↔ g.get p = some mark := by
    obtain ⟨_,⟨l,m,rfl⟩,run⟩ := (fixed_exit e g).mp k
    exact report l m g run
  obtain ⟨g,i⟩ := u.live
  have no := (cross g i f (.inr rfl) b).resolve_right (by simp [f])
  have left : s.has g := sub ((full g).mpr
    ⟨g,Heap.emp,Heap.disj_emp _,(Heap.join_emp _).symm,i,.inl rfl⟩)
  have right := sub ((full (g.join f)).mpr
    ⟨g,f,cross g i _ (.inr rfl),rfl,i,.inr rfl⟩)
  have absurd := (identifies _ right).mpr (by simp [Heap.join,(identifies _ left).mp no])
  simp [f] at absurd

/-- Even after disposal there need not be a nonempty common product.
The stale pointer still identifies the empty-background column. -/
theorem probe_no_common {p b : Loc} (pb : p ≠ b) (w : Value Loc) (Q : HCtx Loc) :
    let x := Value.loc p
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell b (.bool true)))
    ¬ Triple (Sep (Atom (pt x w)) (· = T)) (probe x) (Lower (Sep Q (· = T))) := by
  intro x
  let a := prefer (fun _ : Heap Loc => b)
  apply marker_no_common pb w (.loc b) (probe x) a Q
  intro l _ g run
  let h := (Heap.cell p w).join l
  have old : h.get p = some w := by simp [h,Heap.join]
  obtain ⟨d,m,n⟩ := (probe_eval old a _).mp run
  cases Option.some.inj n
  rw [Heap.get_other _ _ pb.symm,Heap.get_put]
  constructor
  · intro free
    rw [(prefer_free (pick := fun _ => b) free d).mp m]
  · intro same
    cases Option.some.inj same
    exact a.clear m

end
end CSL.Cmd
