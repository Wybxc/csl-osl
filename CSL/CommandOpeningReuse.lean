import CSL.CommandOpening
import CSL.CommandClients

/-! A returned target can be exactly the dangling pointer previously
stored in the descriptor. Holding the descriptor's value fixed at
every later allocation then does not separate the two requests. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {d b t : Loc}

def retryOld (x y : Value Loc) : Cmd Loc :=
  [cmd| if: *x == y then ({probe x} ;; *x := (*x == y)) else *x := #true]

theorem retryOld_source :
    Source (fun ι : Fin 2 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      [cmd| *x := alloc(#()) ;; free(*x) ;; {retryOld x y}]) := by
  unfold retryOld probe
  cmd_source

private theorem retry_old_eval (d b t : Loc) (a : Allocator Loc) (z) :
    retryOld (.loc d) (.loc b) (Heap.cell d (.loc t)) a z ↔
      if t = b then ∃ p, a.offers (Heap.cell d (.loc t)) p ∧
        z = some (Heap.cell d (.bool (decide (p = b))))
      else z = some (Heap.cell d (.bool true)) := by
  have cmp : equal (load (val (.loc d))) (val (.loc b)) (Heap.cell d (.loc t)) =
      some (.bool (decide (t = b))) := by simp [equal,load,val]
  rw [retryOld,branch,cmp]
  by_cases e : t = b
  · rw [ite_eq_left e,decide_eq_true e]
    dsimp only
    rw [probe_then]
    simp [store,slot,equal,load,val,Heap.cell]
  · rw [ite_eq_right e,decide_eq_false e]
    simp [store,slot,val,Heap.cell]

/-- The only second query is beside the same descriptor. -/
theorem retry_old_stable (dt : d ≠ t) (b : Loc) (a a' : Allocator Loc)
    (same : a'.down (Heap.cell d (.loc t)) = a.down (Heap.cell d (.loc t))) :
    let x := Value.loc d
    let g := (Heap.cell t (.unit : Value Loc)).join (Heap.cell d (.loc t))
    let k := free (load (val x)) ;; retryOld x (.loc b)
    k g a = k g a' := by
  intro x g k
  have eq := congrArg (fun u : Allocator Loc => u.offers Heap.emp) same
  simp only [Allocator.down_offers _ (Heap.emp_disj _),Heap.emp_join] at eq
  have key : (Heap.cell t (.unit : Value Loc)).get d = none := Heap.get_other _ _ dt
  funext z
  apply propext
  unfold k g x
  rw [add_cell key,Heap.cell,seq_single _ (free_temp dt.symm (Heap.get_emp t) a),
    seq_single _ (free_temp dt.symm (Heap.get_emp t) a')]
  change retryOld _ _ (Heap.cell d (.loc t)) a _ ↔ retryOld _ _ (Heap.cell d (.loc t)) a' _
  rw [retry_old_eval,retry_old_eval,eq]

/-- A genuine opening always permits a successful repeat. Its
supplied-cell version can lose every successful result. -/
theorem recycled_opening (db : d ≠ b) :
    let x := Value.loc d
    let y := Value.loc b
    let k := free (load (val x)) ;; retryOld x y
    let goal := Lower (Atom (pt x (.bool true)))
    let W := fun f => ∃ t, hsep (pt x (.loc t)) (pt (.loc t) .unit) f
    Triple (Resource (pt x y) (Upper (Atom emp))) ([cmd| *x := alloc(#())] ;; k) goal ∧
      ¬ Triple (Resource W (Upper (Atom emp))) k goal := by
  intro x y k goal W
  rw [resource_upper_atom,resource_upper_atom,hsep_comm emp,hsep_emp,hsep_comm emp,hsep_emp]
  constructor
  · unfold k
    rw [← seq_assoc]
    change Triple _ (probe x ;; retryOld x y) _
    rintro X ⟨r,seenX,pre⟩
    have atRoot {h} (i : r.has h) : h = Heap.cell d (.loc b) := by
      simpa [x,y] using upper_atom.mp pre i
    obtain ⟨h,i⟩ := r.live
    obtain ⟨a,m⟩ := origin seenX i
    have live := atRoot i
    subst h
    let full := probe x ;; retryOld x y
    let out (g : Heap Loc) := ∃ a h, X a (some h) ∧ full h a (some g)
    let yes := Heap.cell d (.bool true)
    have hit : out yes := by
      obtain ⟨p,u⟩ := a.ready (Heap.cell d (.loc b))
      refine ⟨a,_,m,(probe_then ..).mpr ⟨p,u,?_⟩⟩
      rw [retry_old_eval]
      split
      · next e => subst p; exact ⟨b,u,by simp [yes]⟩
      · rfl
    refine ⟨⟨out,yes,hit⟩,sees_extend seenX ?_ (fun _ => Iff.rfl),Group.one yes,?_,?_⟩
    · intro a h j bad
      rw [atRoot (seen seenX j)] at bad
      obtain ⟨t,_,v⟩ := (probe_then ..).mp bad
      change retryOld (.loc d) (.loc b) (Heap.cell d (.loc t)) a none at v
      simp [retry_old_eval] at v
    · rintro _ rfl; exact hit
    · rw [pt_loc,atom_one]
  intro supplied
  obtain ⟨u,fresh⟩ := InfiniteLoc.fresh [b,d]
  have sep : u ≠ b ∧ u ≠ d := by simpa using fresh
  let g := (Heap.cell b (.unit : Value Loc)).join (Heap.cell d (.loc b))
  have start : Upper (Atom W) (Group.one g) := by
    apply upper_atom.mpr
    rintro _ rfl
    exact ⟨b,_,_,cell_disjoint db _ _,Heap.join_comm (cell_disjoint db.symm _ _),by simp [x],by simp⟩
  let a := prefer (fun _ : Heap Loc => u)
  have miss (z) : k g a z ↔ z = some (Heap.cell d (.bool false)) := by
    have key : (Heap.cell b (.unit : Value Loc)).get d = none := Heap.get_other _ _ db
    have clear : (Heap.cell d (.loc b)).get u = none := Heap.get_other _ _ sep.2
    unfold k g x y
    rw [add_cell key,Heap.cell,seq_single _ (free_temp db.symm (Heap.get_emp b) a)]
    change retryOld _ _ (Heap.cell d (.loc b)) a _ ↔ _
    rw [retry_old_eval,ite_eq_left rfl]
    simp [a,prefer_free (pick := fun _ => u) clear,sep.1]
  obtain ⟨s,part,eq⟩ := supplied.force _ start miss
  rw [pt_loc,atom_one] at eq
  subst s
  have bad : Heap.cell d (.bool true) = Heap.cell d (.bool false) :=
    part (x := Heap.cell d (.bool true)) rfl
  simpa using congrArg (fun h : Heap Loc => h.get d) bad

end
end CSL.Cmd
