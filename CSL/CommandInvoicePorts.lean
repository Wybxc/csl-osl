import CSL.CommandInvoices
import CSL.CommandPayload

/-! A lower bound on the actual interface for separately stored
invoices. It applies even to code that is unrelated to the static
sequence, with arbitrary control flow, allocation and pointer tests. -/
namespace CSL.Cmd.Invoices
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {ι : Fin n → Loc}
  {r : Loc} {xs : List (Loc × Int)} {k : Int} {c : (Fin n → Loc) → Cmd Loc}

private theorem build (different : (xs.map Prod.fst).Nodup) :
    ∃ h, bills xs h ∧ (∀ p ∈ xs.map Prod.fst, ∃ v : Int, h.get p = some (.int v)) ∧
      ∀ p, p ∉ xs.map Prod.fst → h.get p = none := by
  induction xs with
  | nil =>
    exact ⟨Heap.emp,rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    simp only [List.map_cons,List.nodup_cons] at different
    obtain ⟨h,m,yes,no⟩ := ih different.2
    refine ⟨_,cell_intro (no a different.1) m,?_,?_⟩
    · intro p t
      rcases List.mem_cons.mp t with rfl|b
      · exact ⟨v,Heap.get_put ..⟩
      · have d : p ≠ a := by rintro rfl; exact different.1 b
        rw [Heap.get_other _ _ d]
        exact yes p b
    · intro p t
      obtain ⟨d,b⟩ := not_or.mp (mt List.mem_cons.mpr t)
      rw [Heap.get_other _ _ d]
      exact no p b

private theorem separate {h : Heap Loc} (m : bills xs h) :
    (xs.map Prod.fst).Nodup ∧ ∀ p ∈ xs.map Prod.fst, h.get p ≠ none := by
  induction xs generalizing h with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    obtain ⟨g,no,t,rfl⟩ := (cell_split a).mp m
    obtain ⟨d,yes⟩ := ih t
    have fresh : a ∉ xs.map Prod.fst := fun b => yes a b no
    refine ⟨List.nodup_cons.mpr ⟨fresh,d⟩,?_⟩
    intro p b
    rcases List.mem_cons.mp b with rfl|u
    · simp
    · rw [Heap.get_other _ _ (show p ≠ a by rintro rfl; exact fresh u)]
      exact yes p u

/-- Repeated invoice cells and invoicing the ledger itself would
make the specification vacuous. There are no other alias restrictions. -/
theorem live_iff (r : Loc) (xs : List (Loc × Int)) (k : Int) :
    (∃ h, hsep (pt (.loc r) (.int k)) (bills xs) h) ↔ (r :: xs.map Prod.fst).Nodup := by
  constructor
  · rintro ⟨_,m⟩
    exact (separate (xs := (r,k) :: xs) m).1
  · intro different
    obtain ⟨h,t,_⟩ := build (xs := (r,k) :: xs) different
    exact ⟨h,t⟩

private theorem cost {D : Int → Prop} (different : (r :: xs.map Prod.fst).Nodup)
    (src : Source c) (exit : ∀ h, hsep (pt (.loc r) (.int k)) (bills xs) h →
      ∃ a k', D k' ∧ c ι h a (some (Heap.cell r (.int k')))) :
    ∃ k', D k' ∧ xs.length + (if k' = k then 0 else 1) ≤ n := by
  obtain ⟨h,t,yes,_⟩ := build (xs := (r,k) :: xs) different
  have own : hsep (pt (.loc r) (.int k)) (bills xs) h := t
  obtain ⟨a,k',e,out⟩ := exit h own
  refine ⟨k',e,?_⟩
  let items := if k' = k then xs.map Prod.fst else r :: xs.map Prod.fst
  have dis : items.Nodup := by
    unfold items
    split
    · exact (List.nodup_cons.mp different).2
    · exact different
  suffices items.length ≤ n by
    by_cases e : k' = k <;> simpa [items,e] using this
  apply src.payload_bound (ι := ι) (h := h) _ dis
  intro p mem
  have sub : p ∈ r :: xs.map Prod.fst := by
    unfold items at mem
    split at mem
    · exact List.mem_cons_of_mem _ mem
    · exact mem
  obtain ⟨v,m⟩ := yes p sub
  refine ⟨_,m,by simp,_,_,out,?_⟩
  by_cases e : p = r
  · subst p
    have eq : k = v := Value.int.inj (Option.some.inj ((show h.get r = some (.int k)
      from load_cell own).symm.trans m))
    have change : k' ≠ k := by
      intro same
      simp only [items,same,↓reduceIte] at mem
      exact (List.nodup_cons.mp different).1 mem
    simp [← eq,change]
  · simp [Heap.cell,Heap.get_other _ _ e]

/-- All the invoices disappear on one reachable exit. If the balance
changes too, the ledger needs an additional port. -/
theorem required {k' : Int} (different : (r :: xs.map Prod.fst).Nodup)
    (src : Source c)
    (spec : Triple (Upper (Atom (hsep (pt (.loc r) (.int k)) (bills xs))))
      (c ι) (Lower (Atom (pt (.loc r) (.int k'))))) :
    xs.length + (if k' = k then 0 else 1) ≤ n := by
  suffices ∃ w, w = k' ∧ xs.length + (if w = k then 0 else 1) ≤ n by
    obtain ⟨_,rfl,bound⟩ := this
    exact bound
  apply cost (ι := ι) different src
  intro h own
  obtain ⟨u,run,b,sub,post⟩ := spec.test .allFree h
    (upper_atom.mpr (by rintro _ rfl; exact own))
  exact ⟨_,k',rfl,(run.mem _).mpr (sub ((post _).mpr (by simp)))⟩

/-- The upper bound still demands a real exit, on which every
invoice has gone. This costs one port per invoice. -/
theorem upper_required (different : (r :: xs.map Prod.fst).Nodup) (src : Source c)
    (spec : Triple (Upper (Atom (hsep (pt (.loc r) (.int k)) (bills xs))))
      (c ι) (Upper (Atom (balances r k (xs.map Prod.snd))))) :
    xs.length ≤ n := by
  suffices ∃ w : Int, True ∧ xs.length + (if w = k then 0 else 1) ≤ n by
    obtain ⟨w,_,bound⟩ := this
    omega
  apply cost (ι := ι) different src
  intro h own
  obtain ⟨u,run,post⟩ := spec.test .allFree h
    (upper_atom.mpr (by rintro _ rfl; exact own))
  obtain ⟨g,m⟩ := u.live
  obtain ⟨paid,_,p⟩ := upper_atom.mp post m
  rw [pt_loc] at p
  subst g
  exact ⟨_,_,trivial,(run.mem _).mpr m⟩

/-- A single nonzero invoice supplies the changed-balance witness,
even if other amounts cancel it when every invoice is credited. -/
theorem sharp {v : Int} (different : (r :: xs.map Prod.fst).Nodup)
    (item : v ∈ xs.map Prod.snd) (nz : v ≠ 0) (src : Source c)
    (spec : Triple (Upper (Atom (hsep (pt (.loc r) (.int k)) (bills xs))))
      (c ι) (Atom (balances r k (xs.map Prod.snd)))) :
    xs.length + 1 ≤ n := by
  have change : k+v ≠ k := by omega
  suffices xs.length + (if k+v = k then 0 else 1) ≤ n by simpa [change] using this
  apply required (k' := k+v) different src (ι := ι) (k := k)
  apply spec.weaken
  intro s b
  refine ⟨Group.one (Heap.cell r (.int (k+v))),?_,by rw [pt_loc,atom_one]⟩
  rintro _ rfl
  exact (b _).mpr ⟨[v],List.singleton_sublist.mpr item,by simp⟩


/-- If a caller requires only an upper bound, simply free every
invoice. This saves the ledger port. When every amount is zero, the
same implementation even satisfies the exact contract. -/
theorem discard (n : Nat) :
    let clear := fun ι : Fin n → Loc => (List.ofFn ι).foldr
      (fun a k => free (val (.loc a)) ;; k) Cmd.skip
    Source clear ∧ ∀ ι (v : Fin n → Int) r k,
      let xs := List.ofFn fun i => (ι i, v i)
      let P := Upper (Atom (hsep (pt (.loc r) (.int k)) (bills xs)))
      let Q := Atom (balances r k (List.ofFn v))
      Triple P (clear ι) (Upper Q) ∧ ((∀ i, v i = 0) → Triple P (clear ι) Q) := by
  intro clear
  let remove := fun l : List Loc => l.foldr (fun a k => free (val (.loc a)) ;; k) Cmd.skip
  have ports (is : List (Fin n)) : Source (fun ι : Fin n → Loc => remove (is.map ι)) := by
    induction is with
    | nil => exact .skip
    | cons i _ ih => exact .seq (.free (.port i)) ih
  constructor
  · simpa only [clear,remove,List.map_ofFn,Function.comp_def,id_eq] using ports (List.ofFn id)
  intro ι v r k xs P Q
  have proof (l : List (Loc × Int)) :
      Triple (Upper (Atom (hsep (pt (.loc r) (.int k)) (bills l)))) (remove (l.map Prod.fst))
        (Atom (pt (.loc r) (.int k))) := by
    induction l with
    | nil =>
      rw [bills,hsep_emp]
      exact (skip_spec _).weaken (upper_unique (pt_unique _ _))
    | cons item l ih =>
      obtain ⟨a,w⟩ := item
      rw [bills,hsep_swap]
      exact (dispose_upper (.loc a) (.int w) _).bind ih
  have t : Triple P (clear ι) (Atom (pt (.loc r) (.int k))) := by
    simpa only [P,clear,xs,remove,List.map_ofFn,Function.comp_def] using proof xs
  constructor
  · apply t.weaken
    intro u m
    apply upper_atom.mpr
    intro h z
    exact ⟨[],List.nil_sublist _,by simpa using (m h).mp z⟩
  · intro zero
    have only (l : List Int) (z : ∀ x ∈ l, x = 0) :
        balances r k l = pt (.loc r) (.int k) := by
      induction l with
      | nil => funext h; simp [balances]
      | cons x l ih =>
        rw [balances_cons,z x (by simp),Int.add_zero,ih (fun i m => z i (List.mem_cons_of_mem _ m))]
        simp
    unfold Q
    rw [only _ (by intro x m; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m; exact zero i)]
    exact t

end
end CSL.Cmd.Invoices
