import CSL.JointTests
import CSL.Offers
import CSL.Steps

/-! An experiment on two rows. The input contains two pointer identities,
one of which names the optional cell. The request number is ordinary
integer data stored in a temporary cell. Only pointer equality is tested. -/
namespace CSL.HeapLang
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

/-- The policy does not see the initialization argument. The next
allocation can depend on the contents of the cell just allocated. -/
def replaceIf (n : Nat) (x : Var) : Expr Loc :=
  [heap| let: u := ref #(n) in
         let: t := ref #() in
         Free t ;; Free u ;;
         if: t = Snd x then (Free (Fst x) ;; ref #()) else #()]

private theorem replace_run (n : Nat) (p q u t : Loc) (h : Heap Loc) (a : Allocator Loc)
    (fst : ∀ b, a.offers h b ↔ b = u)
    (snd : ∀ b, a.offers (h.put u (some (.int n))) b ↔ b = t) (z) :
    fromInput (replaceIf n) (.pair (.loc p) (.loc q),h) a z ↔
      if t = q then (CSL.free (.loc p) ;; alloc .unit) (.unit,h) a z
      else z = some (.unit,h) := by
  let x : Value Loc := .pair (.loc p) (.loc q)
  let h' := h.put u (some (.int n))
  let h'' := h'.put t (some .unit)
  have start (z) : (Raw.ref (Raw.val (.int n))).run (x,h) a z ↔ z = some (.loc u,h') := by
    rw [Raw.ref_val]; simp [alloc,fst,h']
  have next (z) : (Raw.ref (Raw.val .unit)).run (.loc u,h') a z ↔ z = some (.loc t,h'') := by
    rw [Raw.ref_val]; simp [alloc,h'',h',snd]
  have first (z) : (Raw.release (Raw.val (.loc t))).run (.loc t,h'') a z ↔
      z = some (.unit,h') := by
    rw [Raw.free_val,CSL.free,access_hit (show h''.get t = some .unit from Heap.get_put ..)]
    simp [h'',Heap.put_same (a.clear ((snd t).mpr rfl)),h']
  have second (z) : (Raw.release (Raw.val (.loc u))).run (.unit,h') a z ↔
      z = some (.unit,h) := by
    rw [Raw.free_val,CSL.free,access_hit (show h'.get u = some (.int n) from Heap.get_put ..)]
    simp [h',Heap.put_same (a.clear ((fst u).mpr rfl))]
  change (Raw.letIn (Raw.ref (Raw.val (.int n))) fun v =>
    Raw.letIn (Raw.ref (Raw.val .unit)) fun w =>
    Raw.letIn (Raw.release (Raw.val w)) fun _ =>
    Raw.letIn (Raw.release (Raw.val v)) fun _ =>
    Raw.ifThenElse (Raw.equal (Raw.val w) (Raw.project false (Raw.val x)))
      (Raw.letIn (Raw.release (Raw.project true (Raw.val x))) fun _ =>
        Raw.ref (Raw.val .unit)) (Raw.val .unit)).run (x,h) a z ↔ _
  rw [Raw.let_step _ start,Raw.let_step _ next,Raw.let_step _ first,Raw.let_step _ second]
  by_cases e : t = q
  · simp [x,Raw.equal,e,Raw.seq_run]
  · simp [x,Raw.equal,e]; rfl

private def respond (p q u w exit : Loc) (i : Nat) (h : Heap Loc) : Loc :=
  if h.get p = none then exit else
  if h.get u = none then u else
  if h.get u = some (.int i) then q else w

private theorem respond_down (p q u w v r : Loc) (i : Nat) :
    (prefer (respond p q u w v i)).down (Heap.cell p .unit) =
      (prefer (respond p q u w r i)).down (Heap.cell p .unit) := by
  let f := Heap.cell p .unit
  have same (h : Heap Loc) :
      respond p q u w v i (h.join f) = respond p q u w r i (h.join f) := by
    simp [respond,f]
  unfold f at same
  apply Allocator.eq_of_incl <;> intro h b m <;>
    simp only [Allocator.down,prefer,same] at m ⊢ <;> exact m


private theorem respond_round {p q u w : Loc} (exit : Loc) (i n : Nat)
    (up : u ≠ p) (qp : q ≠ p) (qu : q ≠ u) (wp : w ≠ p) (wu : w ≠ u) :
    let f := Heap.cell p .unit
    let a := prefer (respond p q u w exit i)
    let d := a.down f
    let t := if n = i then q else w
    (∀ b, a.offers f b ↔ b = u) ∧
    (∀ b, a.offers (f.put u (some (.int n))) b ↔ b = t) ∧
    (∀ b, d.offers .emp b ↔ b = u) ∧
    (∀ b, d.offers (Heap.cell u (.int n)) b ↔ b = t) := by
  intro f a d t
  have clear : f.get u = none := Heap.get_other _ _ up
  have m : respond p q u w exit i f = u := by simp [respond,f,Heap.cell,Heap.get_other _ _ up]
  have left (b) : a.offers f b ↔ b = u := by
    have k := prefer_free (pick := respond p q u w exit i) (h := f)
      (by rw [m]; exact clear) b
    rw [m] at k; exact k
  let h := f.put u (some (.int n))
  have j : respond p q u w exit i h = t := by
    have lift : (↑n : Int) = ↑i ↔ n = i := ⟨Int.ofNat.inj,congrArg Int.ofNat⟩
    simp [h,t,respond,lift,Heap.get_other _ _ up.symm,show f.get p = some .unit from Heap.get_cell ..]
  have free : h.get t = none := by
    unfold t; split
    · simp [h,f,Heap.cell,Heap.get_other _ _ qu,Heap.get_other _ _ qp]
    · simp [h,f,Heap.cell,Heap.get_other _ _ wu,Heap.get_other _ _ wp]
  have right (b) : a.offers h b ↔ b = t := by
    have k := prefer_free (pick := respond p q u w exit i) (h := h)
      (by rw [j]; exact free) b
    rw [j] at k; exact k
  refine ⟨left,right,?_,?_⟩
  · intro b; unfold d; rw [Allocator.down_offers _ (Heap.emp_disj _),Heap.emp_join]; exact left b
  · intro b
    have dis : (Heap.cell u (.int n)).disj f := (Heap.emp_disj f).put clear _
    unfold d
    rw [Allocator.down_offers _ dis,Heap.cell,← Heap.put_join clear,Heap.emp_join]
    exact right b

private theorem respond_cell {p q u w : Loc} (exit : Loc) (i n : Nat)
    (up : u ≠ p) (qp : q ≠ p) (qu : q ≠ u) (wp : w ≠ p) (wu : w ≠ u) (wq : w ≠ q) (z) :
    let f := Heap.cell p .unit
    let a := prefer (respond p q u w exit i)
    fromInput (replaceIf n) (.pair (.loc p) (.loc q),f) a z ↔
      z = some (if n = i then (.loc exit,Heap.cell exit .unit) else (.unit,f)) := by
  intro f a
  obtain ⟨x,y,_⟩ := respond_round exit i n up qp qu wp wu
  have free (z) : CSL.free (.loc p) (.unit,f) a z ↔ z = some (.unit,.emp) := by
    rw [CSL.free,access_hit (show f.get p = some .unit from Heap.get_cell ..)]
    simp [f,Heap.cell,Heap.put_same (Heap.get_emp p)]
  have last (b) : a.offers .emp b ↔ b = exit := by
    have e := prefer_free (pick := respond p q u w exit i) (Heap.get_emp _) b
    simp only [respond,Heap.get_emp,ite_true] at e
    exact e
  rw [replace_run _ _ _ _ _ _ _ x y]
  by_cases d : n = i
  · unfold f a at free
    unfold a at last
    simp only [d,ite_true,seq_single (alloc .unit) free]
    simp [alloc,last,Heap.cell]
  · simp [d,wq,f]

private theorem respond_empty {p q u w : Loc} (i n : Nat)
    (up : u ≠ p) (qp : q ≠ p) (qu : q ≠ u) (wp : w ≠ p) (wu : w ≠ u) (wq : w ≠ q) (z) :
    let d := (prefer (respond p q u w p i)).down (Heap.cell p .unit)
    fromInput (replaceIf n) (.pair (.loc p) (.loc q),.emp) d z ↔
      z = (if n = i then none else some (.unit,.emp)) := by
  intro d
  obtain ⟨_,_,x,y⟩ := respond_round p i n up qp qu wp wu
  rw [replace_run _ _ _ _ _ _ _ x y]
  by_cases e : n = i
  · simp [e,seq,extend_apply,Outcome.bind_mem,CSL.free,access_missing (Heap.get_emp p)]
  · simp [e,wq]


/-- Data for the two-row example. The same input value is used on the
empty heap and the one-cell heap. The first policy at the empty heap
(index 0) is safe for every request, and index i+1 singles out request i.
This is a proof witness, with no new operator in the language. -/
structure TwoRows (Loc : Type) [InfiniteLoc Loc] where
  x : Row Loc
  y : Row Loc
  win : Row Loc
  shape : ∃ p q, p ≠ q ∧ x = (.pair (.loc p) (.loc q),.emp) ∧
    y = (x.1,Heap.cell p .unit) ∧ win = (.loc p,Heap.cell p .unit)
  d : Nat → Allocator Loc
  a : Nat → Allocator Loc
  b : Nat → Allocator Loc
  gate : ∀ c, Prog c → ∀ i, ¬ c x (d (i+1)) none → c y (a i) = c y (b i)
  empty : ∀ i j, (fromInput (replaceIf (i+1)) x (d j) none ↔ j = i+1) ∧
    ¬ fromInput (replaceIf (i+1)) x (d j) (some win)
  hit : ∀ i j, ¬ fromInput (replaceIf (i+1)) y (a j) none ∧
    (fromInput (replaceIf (i+1)) y (a j) (some win) ↔ i = j)
  miss : ∀ i j, ¬ fromInput (replaceIf (i+1)) y (b j) none ∧
    ¬ fromInput (replaceIf (i+1)) y (b j) (some win)

/-- Four distinct identities suffice. The integer literals refer only
to ordinary stored data. The gate for arbitrary programs follows from
the frame simulation, with no restriction on their internal choices. -/
theorem two_rows (Loc : Type) [InfiniteLoc Loc] : Nonempty (TwoRows Loc) := by
  obtain ⟨r,_,d⟩ := InfiniteLoc.distinct ([] : List Loc)
  let p := r 0
  let q := r 1
  let u := r 2
  let w := r 3
  have up : u ≠ p := (d 0 2 (by decide)).symm
  have qp : q ≠ p := (d 0 1 (by decide)).symm
  have qu : q ≠ u := d 1 2 (by decide)
  have wp : w ≠ p := (d 0 3 (by decide)).symm
  have wu : w ≠ u := (d 2 3 (by decide)).symm
  have wq : w ≠ q := (d 1 3 (by decide)).symm
  let v : Value Loc := .pair (.loc p) (.loc q)
  let f := Heap.cell p .unit
  let e := fun j => (prefer (respond p q u w p j)).down f
  let a := fun i => prefer (respond p q u w p (i+1))
  let b := fun i => prefer (respond p q u w q (i+1))
  refine ⟨⟨(v,.emp),(v,f),(.loc p,f),⟨p,q,qp.symm,rfl,rfl,rfl⟩,e,a,b,?_,?_,?_,?_⟩⟩
  · intro c hc i ok
    have eq : (a i).down f = (b i).down f := respond_down ..
    have other : ¬ c (v,.emp) ((b i).down f) none := by rw [← eq]; exact ok
    have h := hc.local_map (a i) (v,.emp) f (Heap.emp_disj _) ok
    have k := hc.local_map (b i) (v,.emp) f (Heap.emp_disj _) other
    rw [eq] at h
    simpa [attach] using h.trans k.symm
  · intro i j
    simp only [v,e,f,respond_empty j (i+1) up qp qu wp wu wq]
    by_cases h : i+1 = j
    · simp [h]
    · simp [h,Ne.symm h]
  · intro i j
    simp only [v,a,f,respond_cell p (j+1) (i+1) up qp qu wp wu wq]
    by_cases h : i = j <;> simp [h]
  · intro i j
    simp only [v,b,f,respond_cell q (j+1) (i+1) up qp qu wp wu wq]
    by_cases h : i = j <;> simp [h,qp.symm]

end
end CSL.HeapLang
