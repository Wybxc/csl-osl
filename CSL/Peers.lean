import CSL.Lexical

/-! Two cells point to each other. The caller may start at either end.
Deleting the other end and deleting the entry have identical ordinary
contracts at this input. A client that retains its handle distinguishes
them by safety, without allocation, nondeterminism or divergence. -/
namespace CSL.Peers
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc] {p q : Loc}

def entry (p q : Loc) : Row Loc :=
  (.loc p,(Heap.cell p (.loc q)).join (Heap.cell q (.loc p)))

def handles (p q : Loc) : Ctx Loc :=
  Plus (AtRow (entry p q)) (AtRow (entry q p))

theorem same_heap (ne : p ≠ q) : (entry p q).2 = (entry q p).2 :=
  Heap.join_comm (cell_disjoint ne _ _)

private theorem drop_first (ne : p ≠ q) (a : Allocator Loc) (z) :
    CSL.free (.loc p) (entry p q) a z ↔ z = some (.unit,Heap.cell q (.loc p)) := by
  have clear : (Heap.cell q (.loc p)).get p = none := Heap.get_other _ _ ne
  unfold entry CSL.free
  rw [access_hit (Heap.join_owned (Heap.get_cell ..))]
  simp only [Heap.put_join clear]
  simp [Heap.cell,Heap.put_same (Heap.get_emp p)]

theorem drop_handle (ne : p ≠ q) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| Free x]) (entry p q) a z ↔
      z = some (.unit,Heap.cell q (.loc p)) := by
  change (Raw.release (Raw.val (.loc p))).run _ _ _ ↔ _
  rw [Raw.free_val]; exact drop_first ne a z

theorem drop_peer (ne : p ≠ q) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| Free (!x)]) (entry p q) a z ↔
      z = some (.unit,Heap.cell p (.loc q)) := by
  change ((Raw.load (Raw.val (.loc p))).run ;; input CSL.free) (entry p q) a z ↔ _
  have step : ∀ y, CSL.read (.loc p) (entry p q) a y ↔
      y = some (.loc q,(entry p q).2) := read_hit (Heap.join_owned (Heap.get_cell ..)) _ _
  rw [Raw.load_val,seq_single _ step,same_heap ne]
  exact drop_first (Ne.symm ne) a z

/-- The same exact postcondition holds for both calls. -/
theorem same_residue (ne : p ≠ q) :
    let M := Plus (AtRow (Value.unit,Heap.cell p (.loc q)))
      (AtRow (Value.unit,Heap.cell q (.loc p)))
    Triple (handles p q) (fromInput fun x => [heap| Free (!x)]) M ∧
    Triple (handles p q) (fromInput fun x => [heap| Free x]) M := by
  intro M
  constructor
  · exact (Triple.point (drop_peer ne)).plus (Triple.point (drop_peer (Ne.symm ne)))
  · apply ((Triple.point (drop_handle ne)).plus (Triple.point (drop_handle (Ne.symm ne)))).weaken
    intro r h
    obtain ⟨s,t,rfl,u,v⟩ := plus_iff.mp h
    exact plus_iff.mpr ⟨t,s,Group.ext (fun _ => or_comm),v,u⟩

private theorem exact_output {P : Ctx Loc} {c : Comp Loc} {x y : Row Loc}
    (t : Triple (handles p q) c (Plus (AtRow x) (AtRow y))) :
    Triple (handles p q) c P ↔ P ((Group.one x).union (Group.one y)) := by
  rw [plus_rows] at t
  constructor
  · intro u
    let r := (Group.one (entry p q)).union (Group.one (entry q p))
    have start : handles p q r := by rw [handles,plus_rows]; exact fun _ => Iff.rfl
    obtain ⟨s,_,m,g⟩ := (t.both u).run (fixed_sees .allFree r) start
    have eq : s = (Group.one x).union (Group.one y) := Group.ext m
    exact eq ▸ g
  · intro h; apply t.weaken
    intro r a
    have eq : r = (Group.one x).union (Group.one y) := Group.ext a
    exact eq.symm ▸ h

theorem same_contracts (ne : p ≠ q) (Q : Ctx Loc) :
    Triple (handles p q) (fromInput fun x => [heap| Free (!x)]) Q ↔
      Triple (handles p q) (fromInput fun x => [heap| Free x]) Q :=
  (exact_output (same_residue ne).1).trans (exact_output (same_residue ne).2).symm

private theorem free_run (x : Row Loc) :
    fromInput (fun v => [heap| Free v]) x = CSL.free x.1 x := by
  change (Raw.release (Raw.val x.1)).run x = _
  rw [Raw.free_val]

/-- The final release needs precisely the remaining handle's cell.
The contents can be different on every row. -/
theorem release_empty_iff {P : Ctx Loc} :
    Triple P (fromInput fun v => [heap| Free v]) (UnitAtom emp) ↔
      P ⊢ᶜ Upper (Atom fun v h => ∃ w, pt v w h) := by
  rw [unit_emp]
  constructor
  · intro t r m
    obtain ⟨s,e,u⟩ := t.run (fixed_sees .allFree r) m
    apply upper_atom.mpr
    rintro ⟨v,h⟩ hit
    have safe := step_safe e (x := (v,h)) (a := .allFree) ⟨rfl,_,hit,rfl⟩
    rw [free_run] at safe
    obtain ⟨i,rfl⟩ : ∃ i, v = .loc i := by
      apply Classical.byContradiction; intro bad
      exact safe ((access_invalid bad (fun _ => (.unit,none)) ..).mpr rfl)
    cases cell : h.get i with
    | none => exact (safe ((access_missing cell (fun _ => (.unit,none)) ..).mpr rfl)).elim
    | some w =>
      have out : s.has (.unit,h.put i none) := by
        apply (fixed_exit e _).mpr
        refine ⟨_,hit,?_⟩
        rw [free_run]
        exact (access_hit cell (fun _ => (.unit,none)) ..).mpr rfl
      have empty : h.put i none = Heap.emp := congrArg Prod.snd ((u _).mp out)
      refine ⟨w,i,rfl,?_⟩
      calc
        h = h.put i (some w) := (Heap.put_same cell).symm
        _ = (h.put i none).put i (some w) := (Heap.put_put ..).symm
        _ = _ := by rw [empty]; rfl
  · intro pre
    rw [← upper_atRow]
    refine Triple.strengthen ?_ pre
    apply Triple.rows
    rintro ⟨v,h⟩ ⟨w,i,d,a⟩
    change v = _ at d
    change h = _ at a
    subst v h
    change Triple _ _ (Upper (AtRow _))
    rw [upper_atRow]
    have drop := Triple.free (.loc i) w (.loc i)
    rw [atom_cell,unit_emp] at drop
    apply drop.congr
    intro s m x z
    have eq : x = (.loc i,Heap.cell i w) := (m x).mp z
    subst x; exact (free_run (.loc i,Heap.cell i w)).symm

/-- An exact library requirement for this client, with no restriction
on when the library can be silent or how it uses allocation. -/
theorem cleanup_iff (P : Ctx Loc) (lib : Var → Expr Loc) :
    Triple P (fromInput fun x => [heap| {lib x} ;; Free x]) (UnitAtom emp) ↔
    Triple P (fromInput fun x => [heap| {lib x} ;; x])
      (Upper (Atom fun v h => ∃ w, pt v w h)) := by
  rw [keep_input]
  constructor
  · intro t
    have blind : Blind (fromInput (Loc := Loc) fun x => [heap| Free x]) := by
      intro x a b; rw [free_run]; rfl
    obtain ⟨_,u,v⟩ := t.cut_of_blind blind
    exact u.weaken (release_empty_iff.mp v)
  · intro t
    exact t.bind (release_empty_iff.mpr fun _ h => h)

private theorem retain {lib : Var → Expr Loc} {x y : Row Loc} {a : Allocator Loc}
    (u : ∀ z, fromInput lib x a z ↔ z = some y) (z) :
    fromInput (fun v => [heap| {lib v} ;; v]) x a z ↔ z = some (x.1,y.2) :=
  seq_single (constVal x.1) u z

theorem retained (ne : p ≠ q) :
    Triple (handles p q) (fromInput fun x => [heap| Free (!x) ;; x])
      (Upper (Atom fun v h => ∃ w, pt v w h)) := by
  have one (i j : Loc) (diff : i ≠ j) :
      Triple (AtRow (entry i j)) (fromInput fun x => [heap| Free (!x) ;; x])
        (AtRow (.loc i,Heap.cell i (.loc j))) :=
    Triple.point fun a => retain (drop_peer diff a)
  apply ((one p q ne).plus (one q p (Ne.symm ne))).weaken
  rw [plus_rows]
  intro s t
  apply upper_atom.mpr
  intro y h
  have u : y = (.loc p,Heap.cell p (.loc q)) ∨ y = (.loc q,Heap.cell q (.loc p)) := (t y).mp h
  rcases u with rfl | rfl
  · exact ⟨_,p,rfl,rfl⟩
  · exact ⟨_,q,rfl,rfl⟩

theorem double_free (ne : p ≠ q) (a : Allocator Loc) (z) :
    fromInput (fun x => [heap| Free x ;; Free x]) (entry p q) a z ↔ z = none := by
  rw [keep_input,seq_single _ (retain (drop_handle ne a)),free_run]
  have miss : (Heap.cell q (.loc p)).get p = none := Heap.get_other _ _ ne
  exact access_missing miss (fun _ => (.unit,none)) _ _ _

/-- The same complete fixed-precondition theory does not suffice
when a lexical client continues using the input after the call. -/
theorem clients_differ (ne : p ≠ q) :
    Triple (handles p q) (fromInput fun x => [heap| Free (!x) ;; Free x]) (UnitAtom emp) ∧
    ¬ Triple (handles p q) (fromInput fun x => [heap| Free x ;; Free x]) (fun _ => True) := by
  constructor
  · exact (cleanup_iff _ (fun x => [heap| Free (!x)])).mpr (retained ne)
  · intro t
    let r := (Group.one (entry p q)).union (Group.one (entry q p))
    have start : handles p q r := by rw [handles,plus_rows]; exact fun _ => Iff.rfl
    obtain ⟨_,s,_⟩ := t.run (fixed_sees .allFree r) start
    exact step_safe s (x := entry p q) (a := .allFree) ⟨rfl,_,.inl rfl,rfl⟩
      ((double_free ne _ _).mpr rfl)

/-- A second implementation also clears the dangling link. Clients
that release the surviving cell need not know its contents. -/
theorem scrubbed (ne : p ≠ q) :
    Triple (handles p q)
      (fromInput fun x => [heap| (Free (!x) ;; x <- #()) ;; x])
      (Upper (Atom fun v h => ∃ w, pt v w h)) := by
  have assoc (e g k : Var → Expr Loc) :
      fromInput (fun x => thenDo (thenDo (e x) (g x)) (k x)) =
      fromInput (fun x => thenDo (e x) (thenDo (g x) (k x))) := by
    funext z
    simp only [fromInput,input,thenDo,Raw.seq_run,seq_assoc]
  rw [assoc,keep_input]
  apply (retained ne).bind
  apply Triple.rows
  rintro ⟨v,h⟩ ⟨w,i,d,u⟩
  change v = _ at d
  change h = _ at u
  subst v h
  have set : Triple (AtRow (.loc i,Heap.cell i w))
      (fromInput fun x => [heap| x <- #() ;; x]) (AtRow (.loc i,Heap.cell i .unit)) := by
    have t := Triple.write (.loc i) w .unit (.loc i)
    rw [atom_cell,unit_cell] at t
    apply (t.bind (Triple.const _ (.loc i))).congr
    intro r m x ok
    have eq : x = (.loc i,Heap.cell i w) := (m x).mp ok
    subst x
    change _ = (Raw.letIn (Raw.store (Raw.val (.loc i)) (Raw.val .unit))
      (fun _ => Raw.val (.loc i))).run _
    rw [Raw.seq_run,Raw.store_val]; rfl
  exact set.eachOut ⟨_,i,rfl,rfl⟩

/-- The cleanup proof works with either implementation and in any
ordinary frame. The frame itself plays no role in the library contract. -/
theorem cleanup_framed (ne : p ≠ q) (scrub : Bool) (F : HProp Loc) :
    let lib := fun x => if scrub then [heap| Free (!x) ;; x <- #()] else [heap| Free (!x)]
    Triple (Resource F (handles p q))
      (fromInput fun x => [heap| {lib x} ;; Free x]) (Resource F (UnitAtom emp)) := by
  intro lib
  apply Triple.frame _ (fromInput_prog _)
  apply (cleanup_iff _ lib).mpr
  unfold lib
  cases scrub
  · exact retained ne
  · exact scrubbed ne

end
end CSL.Peers
