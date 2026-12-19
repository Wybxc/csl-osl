import CSL.CommandSettlementCases
import CSL.CommandRequery

/-! Which boundary supports replacing one implementation by the other?
First consider all ordinary one-call contracts, with no hypotheses on
the input group. Matching a whole outcome can change the policy for
that one observation. A subsequent operation must keep the real policy. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc]

private theorem transfer {c k : Cmd Loc} {P Q : HCtx Loc}
    (matchRun : ∀ h a, ∃ b, c h a = k h b) (t : Triple P k Q) : Triple P c Q := by
  rintro X ⟨r,m,p⟩
  let Y : Collect Loc (Heap Loc) := fun b z =>
    ∃ h a, X a (some h) ∧ c h a = k h b ∧ z = some h
  have input : Sees Y r := by
    constructor
    · rintro ⟨_,_,_,_,_,bad⟩; contradiction
    · intro h
      constructor
      · rintro ⟨_,_,_,x,_,e⟩; cases Option.some.inj e; exact seen m x
      · intro f
        obtain ⟨a,x⟩ := origin m f
        obtain ⟨b,j⟩ := matchRun h a
        exact ⟨b,h,a,x,j,rfl⟩
  obtain ⟨s,u,q⟩ := t.run input p
  refine ⟨s,sees_extend m ?_ ?_,q⟩
  · intro a h x
    obtain ⟨b,j⟩ := matchRun h a
    rw [j]
    exact step_safe u (a := b) ⟨h,a,x,j,rfl⟩
  · intro g
    rw [exit_iff u]
    constructor
    · rintro ⟨b,h,⟨l,a,x,j,e⟩,v⟩
      cases Option.some.inj e
      exact ⟨a,h,x,by rwa [j]⟩
    · rintro ⟨a,h,x,v⟩
      obtain ⟨b,j⟩ := matchRun h a
      exact ⟨b,h,⟨h,a,x,j,rfl⟩,by rwa [← j]⟩

private theorem offer_at {h g : Heap Loc}
    (free : ∀ x, h.get x = none ↔ g.get x = none) (a : Allocator Loc) :
    ∃ b : Allocator Loc, b.offers g = a.offers h := by
  let b : Allocator Loc := {
    offers := fun f => if f = g then a.offers h else Allocator.allFree.offers f
    ready := by
      intro f
      split
      · exact a.ready h
      · exact Allocator.allFree.ready f
    clear := by
      intro f x
      split
      · rintro m
        subst f
        exact (free x).mp (a.clear m)
      · exact fun m => m }
  exact ⟨b,by simp [b]⟩

private theorem prepare_match (p a : Value Loc) (h : Heap Loc) :
    let c := [cmd| *p := alloc(*a)]
    let k := [cmd| *p := *a ;; *p := alloc(*p)]
    (∀ α, ∃ β, c h α = k h β) ∧ (∀ β, ∃ α, k h β = c h α) := by
  intro c k
  by_cases ok : ∃ i w v, p = .loc i ∧ h.get i = some w ∧ load (val a) h = some v
  · obtain ⟨i,w,v,rfl,l,m⟩ := ok
    let u := h.put i (some v)
    have frees (x) : h.get x = none ↔ u.get x = none := by
      by_cases eq : x = i
      · simp [eq,l,u]
      · rw [show u.get x = h.get x from Heap.get_other _ _ eq]
    have same (α β : Allocator Loc) (offer : α.offers h = β.offers u) : c h α = k h β := by
      have put (z) : store (val (.loc i)) (load (val a)) h β z ↔ z = some u := by
        simp [store,m,slot_val i l,u]
      have write (b) : (u.put b (some v)).put i (some (.loc b)) =
          (h.put b (some v)).put i (some (.loc b)) := by
        apply Heap.ext
        intro x
        by_cases j : x = i
        · simp [j]
        rw [Heap.get_other _ _ j,Heap.get_other _ _ j]
        by_cases f : x = b
        · simp [f]
        rw [Heap.get_other _ _ f,Heap.get_other _ _ f]
        exact Heap.get_other _ _ j
      have slotU := slot_val i (show u.get i = some v from Heap.get_put ..)
      have loadU : load (val (.loc i)) u = some v := Heap.get_put ..
      funext z
      apply propext
      unfold c k
      rw [seq_single _ put]
      simp only [alloc,m,slot_val i l,loadU,slotU,offer,write]
    constructor
    · intro α
      obtain ⟨β,o⟩ := offer_at frees α
      exact ⟨β,same _ _ o.symm⟩
    · intro β
      obtain ⟨α,o⟩ := offer_at (h := u) (g := h) (fun x => (frees x).symm) β
      exact ⟨α,(same _ _ o).symm⟩
  · have invalid : load (val a) h = none ∨ slot (val p) h = none := by
      cases e : load (val a) h with
      | none => exact .inl rfl
      | some v =>
        right
        cases p <;> simp [slot,val]
        rename_i i
        cases l : h.get i with
        | none => simp
        | some w => exact (ok ⟨i,w,v,rfl,l,e⟩).elim
    have faults (α : Allocator Loc) : c h α = k h α := by
      funext z
      apply propext
      unfold c k
      rcases invalid with l|l
      · simp [alloc,seq,extend_apply,Outcome.bind_mem,store,l]
      · cases u : load (val a) h <;> simp [alloc,seq,extend_apply,Outcome.bind_mem,store,l,u]
    exact ⟨fun α => ⟨α,faults α⟩,fun α => ⟨α,(faults α).symm⟩⟩

/-- Exact agreement of all ordinary one-call triples, even on input
groups mixing arbitrary amounts, invalid targets and private data. -/
theorem same_single_call (p a : Value Loc) (P Q : HCtx Loc) :
    Triple P [cmd| *p := alloc(*a)] Q ↔
      Triple P [cmd| *p := *a ;; *p := alloc(*p)] Q :=
  ⟨transfer (fun h => (prepare_match p a h).2),
   transfer (fun h => (prepare_match p a h).1)⟩


/-- Release the record. If its address was the preferred port, restore
the empty slot and check availability again with a unit allocation. -/
def retry (p r : Value Loc) : Cmd Loc :=
  [cmd| free(*p) ;; {recheck p r (probe p)}]

theorem retry_source {m : Nat} (i j : Fin m) :
    Source (fun θ : Fin m → Loc => retry (.loc (θ i)) (.loc (θ j))) := by
  unfold retry recheck probe
  cmd_source

/-- The direct service selected its address on precisely the heap
that is restored on a retry. The same choice is still available. -/
theorem direct_retry (p a r : Value Loc) (n : Int) :
    Triple (Upper (Atom (request p a n))) ([cmd| *p := alloc(*a)] ;; retry p r)
      (Lower (Upper (Atom (hsep (pt p (.bool true)) (pt a (.int n)))))) := by
  have ready := (recheck_hit p r).strengthen (upper_unique (pt_unique _ _))
  have source := Program.seq (probe_program p) (recheck_program p r (probe_program p))
  have hit := frame ready source (pt a (.int n))
  rw [resource_upper_atom] at hit
  rw [retry,← seq_assoc]
  refine (hit.congr ?_).weaken ?_
  · intro _ m h i
    have own := upper_atom.mp m i
    have valid : ∃ j, p = .loc j := by
      obtain ⟨_,_,_,_,v,_⟩ := own
      exact pt_address v
    obtain ⟨j,rfl⟩ := valid
    have old : h.get j = some .unit := load_cell own
    rw [hsep_comm] at own
    have read := load_cell own
    have eq : probe (.loc j) h =
        (alloc (val (.loc j)) (load (val a)) ;; free (load (val (.loc j)))) h := by
      funext α z
      exact propext ((probe_eval old α z).trans (alloc_free_eval old read α z).symm)
    exact congrArg (extend _) eq
  · rintro _ ⟨_,⟨s,sub,t⟩,_,all⟩
    obtain ⟨x,i⟩ := s.live
    obtain ⟨f,d,k,u⟩ := all x (sub i)
    exact lower_upper_atom.mpr ⟨_,u,x,f,d,rfl,(t x).mp i,k⟩


/-- The staged service can receive r but the retry from the restored
slot can be forced to receive a distinct free address. Every allocation
is released and the final answer is exactly false. -/
theorem staged_false {p a r : Loc} {h : Heap Loc} {n : Int}
    (old : h.get p = some .unit) (money : h.get a = some (.int n))
    (vacant : h.get r = none) :
    let x := Value.loc p
    let y := Value.loc a
    ∃ α, ∀ z, ([cmd| *x := *y ;; *x := alloc(*x)] ;; retry x (.loc r)) h α z ↔
      z = some (h.put p (some (.bool false))) := by
  intro x y
  obtain ⟨b,f⟩ := (h.put r (some .unit)).fresh
  have br : b ≠ r := by rintro rfl; simp at f
  rw [Heap.get_other _ _ br] at f
  have bp : b ≠ p := by rintro rfl; simp [old] at f
  have rp : r ≠ p := by rintro rfl; simp [old] at vacant
  obtain ⟨α,d,s⟩ := prescribe_handles p a b n r old money f vacant
  have first z : ([cmd| *x := *y ;; *x := alloc(*x)] ;; free (load (val x))) h α z ↔
      z = some (h.put p (some (.loc r))) := by
    rw [seq_single _ s]
    have free : (h.put p (some (.int n))).get r = none :=
      (Heap.get_other _ _ rp).trans vacant
    rw [free_temp rp free α z,Heap.put_put]
  have next z : probe x h α z ↔ z = some (h.put p (some (.loc b))) := by
    have read : load (val y) h = some (.int n) := money
    rw [probe_eval old,(alloc_free_eval old read α z).symm,seq_single _ d]
    exact free_temp bp f α z
  have reset (z) : store (val x) (val .unit) (h.put p (some (.loc r))) α z ↔
      z = some h := by
    simp [store,x,val,slot,Heap.put_same old]
  have eq : equal (load (val x)) (val (.loc r)) (h.put p (some (.loc r))) =
      some (.bool true) := by simp [equal,x,load,val]
  refine ⟨α,?_⟩
  intro z
  rw [retry,← seq_assoc,seq_single _ first,recheck,branch,eq]
  change (store (val x) (val .unit) ;; (probe x ;;
    store (val x) (equal (load (val x)) (val (.loc r))))) (h.put p (some (.loc r))) α z ↔ _
  rw [seq_single _ reset,seq_single _ next]
  simp [store,slot,x,val,equal,load,br]

theorem staged_retry_fails (p a r : Loc) (n : Int)
    (pa : p ≠ a) (rp : r ≠ p) (ra : r ≠ a) :
    let x := Value.loc p
    let y := Value.loc a
    ¬ Triple (Upper (Atom (request x y n)))
      ([cmd| *x := *y ;; *x := alloc(*x)] ;; retry x (.loc r))
      (Lower (Upper (Atom (hsep (pt x (.bool true)) (pt y (.int n)))))) := by
  intro x y t
  let h := (Heap.cell p .unit).join (Heap.cell a (.int n))
  have m : request x y n h := ⟨_,_,cell_disjoint pa _ _,rfl,by simp [x],by simp [y]⟩
  have old : h.get p = some .unit := load_cell m
  have money : h.get a = some (.int n) := by
    rw [request,hsep_comm] at m
    exact load_cell m
  have vacant : h.get r = none := (Heap.join_none ..).mpr
    ⟨Heap.get_other Heap.emp _ rp,Heap.get_other Heap.emp _ ra⟩
  obtain ⟨α,v⟩ := staged_false old money vacant
  have one : Upper (Atom (request x y n)) (Group.one h) :=
    upper_atom.mpr (by rintro _ rfl; exact m)
  obtain ⟨_,e,k⟩ := lower_upper_atom.mp (t.force α one v)
  change _ = h.put p (some (.bool false)) at e
  subst_vars
  have ok := load_cell k
  simp [x,load,val] at ok

end
end CSL.Cmd.Settlement
