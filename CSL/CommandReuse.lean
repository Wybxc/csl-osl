import CSL.CommandIsolation
import CSL.CommandRelease

/-! A client with a single declared slot and no embedded address.
It can tell whether a fresh cell has reused a pointer. It releases all
temporary storage and exposes just one Boolean. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {p q b : Loc} {h : Heap Loc} {w : Value Loc}

/-- Save the previous value inside the fresh cell. Test identity before
freeing the cell and replace the stale pointer by the answer. -/
def reuseTest (x : Value Loc) : Cmd Loc := [cmd|
  *x := alloc(*x) ;;
  if: *x == **x then (free(*x) ;; *x := #true)
  else (free(*x) ;; *x := #false)]

theorem reuse_source : Source (fun ι : Fin 1 → Loc => reuseTest (.loc (ι 0))) := by
  cmd_source

theorem reuse_eval (old : h.get p = some w) (a : Allocator Loc) (z) :
    reuseTest (.loc p) h a z ↔ ∃ b, a.offers h b ∧
      z = some (h.put p (some (.bool (decide (Value.loc b = w))))) := by
  let x := Value.loc p
  let next := [cmd| if: *x == **x then (free(*x) ;; *x := #true)
                     else (free(*x) ;; *x := #false)]
  have step b (u : a.offers h b) :
      next ((h.put b (some w)).put p (some (.loc b))) a z ↔
        z = some (h.put p (some (.bool (decide (Value.loc b = w))))) := by
    let g := (h.put b (some w)).put p (some (.loc b))
    have ne : b ≠ p := by rintro rfl; simpa [old] using a.clear u
    have read : load (val x) g = some (.loc b) := Heap.get_put ..
    have ref : g.get b = some w := (Heap.get_other _ _ ne).trans (Heap.get_put ..)
    have eq : equal (load (val x)) (load (load (val x))) g =
        some (.bool (decide (Value.loc b = w))) := by
      unfold equal
      rw [read]
      have saved : load (load (val x)) g = some w := by rw [load,read]; exact ref
      rw [saved]; rfl
    have finish (v : Bool) :
        (free (load (val x)) ;; store (val x) (val (.bool v))) g a z ↔
          z = some (h.put p (some (.bool v))) := by
      rw [seq_single _ (free_temp (w := w) ne (a.clear u) a)]
      simp [store,val,x,slot,Heap.put_put]
    change next g a z ↔ _
    unfold next
    rw [branch,eq]
    cases decide (Value.loc b = w)
    · exact finish false
    · exact finish true
  change (alloc (val x) (load (val x)) ;; next) h a z ↔ _
  rw [seq,extend_apply,Outcome.bind_mem]
  have read : load (val x) h = some w := old
  simp only [alloc,read,show slot (val x) h = some p from slot_val p old]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨b,u,t⟩,v⟩)
    · contradiction
    · cases Option.some.inj t
      exact ⟨b,u,(step b u).mp v⟩
  · rintro ⟨b,u,t⟩
    exact .inr ⟨_,⟨b,u,rfl⟩,(step b u).mpr t⟩

/-- The exact contract for a negative answer is equivalent to a
pure ownership obligation. A non-address never matches a fresh pointer. -/
theorem reuse_false_iff (x v : Value Loc) (F : HProp Loc) :
    Triple (Atom (hsep (pt x v) F)) (reuseTest x)
      (Atom (hsep (pt x (.bool false)) F)) ↔
    ∀ ⦃h⦄, hsep (pt x v) F h → wand (pt v .unit) (fun _ => False) h := by
  constructor
  · intro t h m
    apply (wand_pt_false _ _ _).mpr
    rintro q rfl missing
    obtain ⟨p,rfl⟩ : ∃ p, x = .loc p := by
      obtain ⟨_,_,_,_,f,_⟩ := m
      exact pt_address f
    let s : Group (Heap Loc) := ⟨hsep (pt (.loc p) (.loc q)) F,h,m⟩
    obtain ⟨r,obs,post⟩ := t.run (fixed_sees .allFree s) (fun _ => Iff.rfl)
    have old : h.get p = some (.loc q) := load_cell m
    have out : r.has (h.put p (some (.bool true))) :=
      (fixed_exit obs _).mpr ⟨h,m,(reuse_eval old _ _).mpr ⟨q,missing,by simp⟩⟩
    have bad : (h.put p (some (.bool true))).get p = some (.bool false) :=
      load_cell ((post _).mp out)
    simp at bad
  · intro held
    apply (assign F x v (.bool false) (e := val (.bool false)) (by intros; rfl)).congr
    intro r b h t
    have m := (b h).mp t
    obtain ⟨p,rfl⟩ : ∃ p, x = .loc p := by
      obtain ⟨_,_,_,_,f,_⟩ := m
      exact pt_address f
    have old : h.get p = some v := load_cell m
    funext a z; apply propext
    rw [reuse_eval old]
    have slot_ok : slot (val (.loc p)) h = some p := slot_val p old
    simp only [store,val,slot_ok,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    constructor
    · intro e
      obtain ⟨q,u⟩ := a.ready h
      have ne : Value.loc q ≠ v := fun l =>
        (wand_pt_false ..).mp (held m) l.symm (a.clear u)
      exact ⟨q,u,by simpa [ne] using e⟩
    · rintro ⟨q,u,e⟩
      have ne : Value.loc q ≠ v := fun l =>
        (wand_pt_false ..).mp (held m) l.symm (a.clear u)
      simpa [ne] using e

/-- A live target makes the answer independent of the hidden policy
and permits a full product with any disjoint background group. -/
theorem reuse_live (x y v : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Atom (hsep (pt x y) (pt y v))) R) (reuseTest x)
      (Sep (Atom (hsep (pt x (.bool false)) (pt y v))) R) := by
  have code : Program (reuseTest x) := by repeat' constructor
  refine independent ((reuse_false_iff x y (pt y v)).mpr ?_) code (tight_atom _) R
  intro h t
  apply (wand_pt_false ..).mpr
  rintro b rfl
  rw [hsep_comm] at t
  have old : h.get b = some v := load_cell t
  simp [old]

/-- A dangling target can be returned without inspecting an address
representation. The local Boolean then reports a background bit. -/
theorem reuse_dangling {p b : Loc} (pb : p ≠ b) (Q : HCtx Loc) :
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell b (.bool true)))
    ¬ Triple (Sep (Atom (pt (.loc p) (.loc b))) (· = T)) (reuseTest (.loc p))
      (Lower (Sep Q (· = T))) := by
  let a := prefer (fun _ : Heap Loc => b)
  apply marker_no_common pb (.loc b) (.bool true) _ a Q
  intro l _ g run
  let h := (Heap.cell p (.loc b)).join l
  have old : h.get p = some (.loc b) := by simp [h,Heap.join]
  obtain ⟨d,m,n⟩ := (reuse_eval old a _).mp run
  cases Option.some.inj n
  rw [Heap.get_other _ _ pb.symm,Heap.get_put]
  constructor
  · intro free
    rw [(prefer_free (pick := fun _ => b) free d).mp m]
    simp
  · intro same
    have eq : d = b := by simpa using same
    exact eq ▸ a.clear m

/-- The first call generates and frees the very pointer tested by
the second. The initial slot need not contain any address. -/
theorem recycle_source :
    Source (fun ι : Fin 1 → Loc =>
      let p := Value.loc (ι 0)
      probe p ;; reuseTest p) := by
  cmd_source

theorem recycle_eval (old : h.get p = some w) (a : Allocator Loc) (z) :
    (probe (.loc p) ;; reuseTest (.loc p)) h a z ↔
      ∃ b, a.offers h b ∧ ∃ d, a.offers (h.put p (some (.loc b))) d ∧
        z = some (h.put p (some (.bool (decide (d = b))))) := by
  rw [seq,extend_apply,Outcome.bind_mem]
  simp only [probe_eval old]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨b,u,t⟩,v⟩)
    · contradiction
    · cases Option.some.inj t
      obtain ⟨d,g,k⟩ := (reuse_eval (Heap.get_put ..) _ _).mp v
      refine ⟨b,u,d,g,?_⟩
      simpa using k
  · rintro ⟨b,u,d,g,k⟩
    exact .inr ⟨_,⟨b,u,rfl⟩,(reuse_eval (Heap.get_put ..) _ _).mpr ⟨d,g,by simpa using k⟩⟩

/-- The whole result is Boolean and the slot is the only live cell.
This holds under all policies. -/
theorem recycle_slot (p : Loc) (w : Value Loc) :
    let x := Value.loc p
    Triple (Atom (pt x w)) (probe x ;; reuseTest x)
      (Upper (Atom (fun h => ∃ t, pt x (.bool t) h))) := by
  intro x
  apply Triple.strengthen (P := Upper (Atom (pt x w))) _ (fun r m => ⟨r,fun _ t => t,m⟩)
  apply each
  intro h m a
  change pt (.loc p) w h at m
  rw [pt_loc] at m
  subst h
  simp only [x,recycle_eval (Heap.get_cell p w)]
  obtain ⟨b,t⟩ := a.ready (Heap.cell p w)
  obtain ⟨d,u⟩ := a.ready ((Heap.cell p w).put p (some (.loc b)))
  refine ⟨by simp,⟨_,b,t,d,u,rfl⟩,?_⟩
  rintro _ ⟨l,_,r,_,m⟩
  cases Option.some.inj m
  exact ⟨decide (r = l),p,rfl,Heap.put_put ..⟩

theorem recycle_clear (p : Loc) (w : Value Loc) (R : HCtx Loc) :
    let x := Value.loc p
    Triple (Sep (Atom (pt x w)) R)
      ((probe x ;; reuseTest x) ;; [cmd| *x := #()]) (Sep (Atom (pt x .unit)) R) := by
  intro x
  have ends := (recycle_slot p w).weaken
    (Q' := Upper (Atom (fun h => ∃ v, pt x v h))) (by
      intro r b
      apply upper_atom.mpr
      intro h t
      obtain ⟨v,m⟩ := upper_atom.mp b t
      exact ⟨.bool v,m⟩)
  exact independent (ends.bind (overwrite x .unit))
    (.seq (recycle_source.program (fun _ => p)) (.store (.val _) (.val _))) (tight_atom _) R

/-- No initial pointer other than the port is needed. The very same
policy returns b first in both columns. On the second call it changes
its answer if the background cell is present. Even a nonempty common
product is impossible, regardless of how the result is decomposed. -/
theorem recycle_no_common {p q : Loc} (pq : p ≠ q) (Q : HCtx Loc) :
    let x := Value.loc p
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell q (.bool true)))
    ¬ Triple (Sep (Atom (pt x .unit)) (· = T)) (probe x ;; reuseTest x)
      (Lower (Sep Q (· = T))) := by
  obtain ⟨b,nb⟩ := InfiniteLoc.fresh [p,q]
  obtain ⟨d,nd⟩ := InfiniteLoc.fresh [p,q,b]
  simp at nb nd
  let pick := fun h : Heap Loc =>
    if h.get p = some (.loc b) ∧ h.get q ≠ none then d else b
  intro x
  apply marker_no_common pq .unit (.bool true) _ (prefer pick) Q
  intro l allowed g run
  let h := (Heap.cell p .unit).join l
  have old : h.get p = some .unit := Heap.join_owned (Heap.get_cell ..)
  have clear (v) (np : v ≠ p) (nq : v ≠ q) : h.get v = none := by
    unfold h
    rw [Heap.join_none]
    refine ⟨Heap.get_other _ _ np,?_⟩
    rcases allowed with rfl|rfl
    · rfl
    · exact Heap.get_other _ _ nq
  obtain ⟨i,t,j,u,e⟩ := (recycle_eval old (prefer pick) _).mp run
  have first : pick h = b := by simp [pick,old]
  have fresh : h.get (pick h) = none := first.symm ▸ clear _ nb.1 nb.2
  have first_eq := ((prefer_free (pick := pick) fresh i).mp t).trans first
  subst i
  let k := h.put p (some (.loc b))
  have second : k.get (pick k) = none := by
    unfold pick
    split
    · exact (Heap.get_other _ _ nd.1).trans (clear d nd.1 nd.2.1)
    · exact (Heap.get_other _ _ nb.1).trans (clear b nb.1 nb.2)
  have second_eq := (prefer_free (pick := pick) second j).mp u
  cases Option.some.inj e
  rw [Heap.get_other _ _ pq.symm,Heap.get_put,second_eq]
  by_cases m : h.get q = none <;> simp [pick,m,k,Heap.get_other _ _ pq.symm,nd.2.2]

/-- Both backgrounds are invisible to every read-only path. Even
fault-preserving simulation for all commands leaves the two allocator
transformations free to disagree about reuse. -/
theorem isolated_without_common {p q : Loc} (pq : p ≠ q) :
    let ι := fun _ : Fin 1 => p
    let h := Heap.cell p .unit
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell q (.bool true)))
    (∀ f, T.has f → ∀ (a : Allocator Loc) (k : (Fin 1 → Loc) → Cmd Loc), Source k →
        k ι (h.join f) a = (fun g => g.join f) <$> k ι h (a.down f)) ∧
    ¬ ∃ Q, Triple (Sep (Atom (pt (.loc p) .unit)) (· = T))
      (probe (.loc p) ;; reuseTest (.loc p)) (Lower (Sep Q (· = T))) := by
  intro ι h T
  refine ⟨?_,by rintro ⟨Q,t⟩; exact recycle_no_common pq Q t⟩
  intro f i a
  have clear : f.get p = none := by
    rcases i with rfl|rfl
    · rfl
    · exact Heap.get_other _ _ pq
  apply (frame_all_iff a ((Heap.emp_disj f).put clear (some .unit))).mpr
  intro b r
  have eq : b = p := (root_only (v := .unit) (by simp)).mp r
  exact eq.symm ▸ clear

end
end CSL.Cmd
