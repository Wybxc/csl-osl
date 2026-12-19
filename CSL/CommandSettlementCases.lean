import CSL.CommandSettlement

/-! Both implementations are source libraries. The contract is
inhabited and the internal address variation is observable before the
client finishes processing the request. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

theorem direct_source :
    Source (fun θ : Fin 2 → Loc =>
      let p := Value.loc (θ 0)
      let a := Value.loc (θ 1)
      [cmd| *p := alloc(*a)]) := by
  cmd_source

theorem staged_source :
    Source (fun θ : Fin 2 → Loc =>
      let p := Value.loc (θ 0)
      let a := Value.loc (θ 1)
      [cmd| *p := *a ;; *p := alloc(*p)]) := by
  cmd_source

variable (p a q r : Loc) (n k : Int)

/-- The declined heap has no ledger. The approved heap has exactly one.
The four physical addresses are caller-supplied and pairwise distinct. -/
theorem batch_live (distinct : [p,a,q,r].Nodup) :
    ∃ s, Sep (Atom (request (.loc p) (.loc a) n))
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))) s := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨pa,pq,pr⟩,⟨aq,ar⟩,qr⟩ := distinct
  let h := (Heap.cell p .unit).join (Heap.cell a (.int n))
  let yes := (Heap.cell q (.bool true)).join (Heap.cell r (.int k))
  let no := Heap.cell q (.bool false)
  let u := Group.one h
  let t := (Group.one yes).union (Group.one no)
  have own : Atom (request (.loc p) (.loc a) n) u := by
    apply upper_unique (cell_unique _ _ (pt_unique _ _))
    apply upper_atom.mpr
    rintro _ rfl
    exact ⟨_,_,cell_disjoint pa _ _,rfl,by simp,by simp⟩
  have pos : Atom (decision (.loc q) (.loc r) k true) (Group.one yes) := by
    apply upper_unique (cell_unique _ _ (pt_unique _ _))
    apply upper_atom.mpr
    rintro _ rfl
    exact ⟨_,_,cell_disjoint qr _ _,rfl,by simp,by simp⟩
  have neg : Atom (decision (.loc q) (.loc r) k false) (Group.one no) := by
    simp only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp,pt_loc,atom_one,no]
  have d : ∀ g, u.has g → ∀ f, t.has f → g.disj f := by
    rintro _ rfl _ (e|e)
    · change _ = yes at e
      subst_vars
      apply Heap.disj.symm
      exact (Heap.disj_join ..).mpr
        ⟨((Heap.disj_join ..).mpr ⟨cell_disjoint pq _ _,cell_disjoint pr _ _⟩).symm,
         ((Heap.disj_join ..).mpr ⟨cell_disjoint aq _ _,cell_disjoint ar _ _⟩).symm⟩
    · change _ = no at e
      subst_vars
      exact ((Heap.disj_join ..).mpr ⟨cell_disjoint (Ne.symm pq) _ _,cell_disjoint (Ne.symm aq) _ _⟩).symm
  have live : ∃ w, hsep u.has t.has w :=
    ⟨_,h,no,d h rfl no (.inr rfl),rfl,rfl,.inr rfl⟩
  exact ⟨⟨_,live⟩,u,t,own,plus_iff.mpr ⟨_,_,rfl,pos,neg⟩,d,fun _ => Iff.rfl⟩


/-- A full product has an approved and a declined instance of the
same local part. The local part must leave the ledger address free.
Consequently a decline in that product leaves the address free too. -/
private theorem declined_gap {s : Group (Heap Loc)} {D : HCtx Loc}
    (part : Lower (Sep D (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false)))) s) :
    ∃ g, s.has g ∧ g.get r = none := by
  obtain ⟨z,sub,u,t,_,parts,d,e⟩ := part
  obtain ⟨l,b,rfl,y,m⟩ := plus_iff.mp parts
  obtain ⟨g,j⟩ := u.live
  obtain ⟨i,o⟩ := l.live
  obtain ⟨f,w⟩ := b.live
  have ledger : hsep (pt (.loc r) (.int k)) (pt (.loc q) (.bool true)) i := by
    rw [hsep_comm]
    exact (y i).mp o
  have present : i.get r = some (.int k) := load_cell ledger
  have empty := (d g j i (.inl o) r).resolve_right (by simp [present])
  refine ⟨g.join f,sub ((e _).mpr ⟨g,f,d _ j _ (.inr w),rfl,j,.inr w⟩),
    (Heap.join_none ..).mpr ⟨empty,?_⟩⟩
  have no := (m f).mp w
  simp only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp,pt_loc] at no
  subst f
  have ne : r ≠ q := by
    intro eq
    have flag : i.get q = some (.bool true) := load_cell ((y i).mp o)
    rw [eq,flag] at present
    cases Option.some.inj present
  exact Heap.get_other Heap.emp _ ne

/-- A policy that prefers the ledger address fills it whenever it
is missing. Every normal result contains that address. No alternative
decomposition can supply a nonempty common product. -/
theorem direct_no_common (distinct : [p,a,q,r].Nodup) (D : HCtx Loc) :
    let P := Atom (request (.loc p) (.loc a) n)
    let R := Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false))
    ¬ Triple (Sep P R) (alloc (val (.loc p)) (load (val (.loc a)))) (Lower (Sep D R)) := by
  intro P R t
  obtain ⟨s,h⟩ := batch_live p a q r n k distinct
  let policy := prefer (fun _ : Heap Loc => r)
  obtain ⟨_,out,g⟩ := t.run (fixed_sees policy s) h
  obtain ⟨x,m,gap⟩ := declined_gap q r k g
  obtain ⟨_,l,⟨rfl,_⟩,step⟩ := (exit_iff out x).mp m
  unfold alloc at step
  split at step
  · obtain ⟨b,o,z⟩ := step
    cases Option.some.inj z
    rename_i w j _ _
    by_cases same : r = j
    · simp [same] at gap
    rw [Heap.get_other _ _ same] at gap
    by_cases old : l.get r = none
    · have pick : b = r := (prefer_free (pick := fun _ => r) old b).mp o
      simp [pick] at gap
    by_cases bEq : r = b
    · simp [bEq] at gap
    exact old ((Heap.get_other _ _ bEq).symm.trans gap)
  · contradiction


/-- A single policy can supply any two requested free addresses to
the two implementations on this input, in either order. -/
theorem prescribe_handles {h : Heap Loc} (b : Loc)
    (slotOld : h.get p = some .unit) (amount : h.get a = some (.int n))
    (vacant : h.get r = none) (free : h.get b = none) :
    let x := Value.loc p
    let y := Value.loc a
    ∃ α : Allocator Loc,
      (∀ z, [cmd| *x := alloc(*y)] h α z ↔
        z = some ((h.put r (some (.int n))).put p (some (.loc r)))) ∧
      (∀ z, [cmd| *x := *y ;; *x := alloc(*x)] h α z ↔
        z = some (((h.put p (some (.int n))).put b (some (.int n))).put p (some (.loc b)))) := by
  intro x y
  have bp : b ≠ p := by rintro rfl; simp [slotOld] at free
  let pick := fun g : Heap Loc => if g.get p = some .unit then r else b
  let u := h.put p (some (.int n))
  have o : ∀ l, (prefer pick).offers h l ↔ l = r := by
    have v : pick h = r := by simp [pick,slotOld]
    intro l
    rw [prefer_free (by rwa [v]),v]
  have s : ∀ l, (prefer pick).offers u l ↔ l = b := by
    have v : pick u = b := by simp [pick,u]
    intro l
    rw [prefer_free (by rwa [v,Heap.get_other _ _ bp]),v]
  have read : load (val y) h = some (.int n) := amount
  have get : load (val x) u = some (.int n) := Heap.get_put ..
  refine ⟨prefer pick,?_,?_⟩
  · intro z
    simp [alloc,read,x,slot_val p slotOld,o]
  · have write (z) : store (val x) (load (val y)) h (prefer pick) z ↔ z = some u := by
      simp [store,x,read,slot_val p slotOld,u]
    intro z
    rw [seq,extend_apply,Outcome.bind_mem]
    simp only [write,reduceCtorEq]
    have occupied : slot (val x) u = some p := slot_val p (Heap.get_put ..)
    simp [alloc,get,occupied,s,u]

/-- On a declined input the immediate library can receive the ledger
address while the staged one receives a different address from the very
same policy. Neither implementation observes an address representation. -/
theorem different_handles {h : Heap Loc}
    (slotOld : h.get p = some .unit) (amount : h.get a = some (.int n))
    (vacant : h.get r = none) :
    let x := Value.loc p
    let y := Value.loc a
    ∃ (α : Allocator Loc) (b : Loc), b ≠ r ∧
      (∀ z, [cmd| *x := alloc(*y)] h α z ↔
        z = some ((h.put r (some (.int n))).put p (some (.loc r)))) ∧
      (∀ z, [cmd| *x := *y ;; *x := alloc(*x)] h α z ↔
        z = some (((h.put p (some (.int n))).put b (some (.int n))).put p (some (.loc b)))) := by
  intro x y
  obtain ⟨b,free⟩ := (h.put r (some .unit)).fresh
  have br : b ≠ r := by rintro rfl; simp at free
  rw [Heap.get_other _ _ br] at free
  obtain ⟨α,m⟩ := prescribe_handles p a r n b slotOld amount vacant free
  exact ⟨α,b,br,m⟩

end
end CSL.Cmd.Settlement
