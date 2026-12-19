import CSL.CommandReuse
import CSL.CommandSlot

/-! A slot contract can be checked on an arbitrary group of initial
heaps. The target, contents and rest of the heap can vary together.
None of those choices are arguments to the program. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {P Q : HCtx Loc} {x : Value Loc}

theorem reuse_shape (x v : Value Loc) :
    Triple (Atom (pt x v)) (reuseTest x) (Upper (Atom (fun h => ∃ w, pt x w h))) := by
  apply Triple.strengthen (P := Upper (Atom (pt x v))) _ (fun r m => ⟨r,fun _ i => i,m⟩)
  apply each
  rintro _ ⟨p,rfl,rfl⟩ a
  simp only [reuse_eval (Heap.get_cell p v)]
  obtain ⟨b,u⟩ := a.ready (Heap.cell p v)
  refine ⟨by simp,⟨_,b,u,rfl⟩,?_⟩
  rintro _ ⟨d,_,e⟩
  cases Option.some.inj e
  exact ⟨_,p,rfl,Heap.put_put ..⟩

/-- A complete criterion in ordinary assertions. Each heap may have
its own stored value. No input can fault, even when other inputs return. -/
theorem reuse_answer_iff (x : Value Loc) :
    Triple P (reuseTest x) (Upper (Atom (hsep (pt x (.bool false)) (fun _ => True)))) ↔
    P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h ∧
      wand (pt v .unit) (fun _ => False) h)) := by
  constructor
  · intro t r m
    obtain ⟨s,obs,post⟩ := t.run (fixed_sees .allFree r) m
    apply upper_atom.mpr
    intro h hit
    have valid : slot (val x) h ≠ none := by
      intro absent
      apply step_safe obs (a := .allFree) (x := h) ⟨rfl,h,hit,rfl⟩
      apply seq_fault.mpr
      left
      cases read : load (val x) h <;> simp [alloc,read,absent]
    obtain ⟨p,v,rfl,old⟩ : ∃ p v, x = .loc p ∧ h.get p = some v := by
      cases x with
      | loc p =>
        cases u : h.get p with
        | none => simp [slot,val,u] at valid
        | some v => exact ⟨p,v,rfl,u⟩
      | _ => exact (valid rfl).elim
    refine ⟨v,(cell_split p).mpr ⟨h.put p none,Heap.get_put ..,trivial,
      by rw [Heap.put_put, Heap.put_same old]⟩,(wand_pt_false ..).mpr ?_⟩
    rintro q rfl absent
    have out : s.has (h.put p (some (.bool true))) :=
      (fixed_exit obs _).mpr ⟨h,hit,(reuse_eval old _ _).mpr ⟨q,absent,by simp⟩⟩
    have bad : (h.put p (some (.bool true))).get p = some (.bool false) :=
      load_cell (upper_atom.mp post out)
    simp at bad
  · intro held
    refine Triple.strengthen (each ?_) held
    rintro h ⟨v,m,w⟩ a
    obtain ⟨p,rfl⟩ : ∃ p, x = .loc p := by
      obtain ⟨_,_,_,_,cell,_⟩ := m
      exact pt_address cell
    have old : h.get p = some v := load_cell m
    obtain ⟨q,u⟩ := a.ready h
    simp only [reuse_eval old]
    refine ⟨by simp,⟨_,q,u,rfl⟩,?_⟩
    rintro _ ⟨b,t,e⟩
    have ne : Value.loc b ≠ v := fun d => (wand_pt_false ..).mp w d.symm (a.clear t)
    cases Option.some.inj e
    simp only [ne,decide_false]
    exact (cell_split p).mpr ⟨h.put p none,Heap.get_put ..,trivial,by rw [Heap.put_put]⟩

private theorem owns_slot
    (held : P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h ∧
        wand (pt v .unit) (fun _ => False) h))) :
    P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h)) := by
  intro r u
  apply upper_atom.mpr
  intro h i
  obtain ⟨v,m,_⟩ := upper_atom.mp (held u) i
  exact ⟨v,m⟩

theorem reuse_independent (t : Triple P (reuseTest x) Q)
    (held : P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h ∧
      wand (pt v .unit) (fun _ => False) h))) (R : HCtx Loc) :
    Triple (Sep P R) (reuseTest x) (Sep Q R) :=
  independent_slot t (by repeat' constructor) (reuse_shape x) (owns_slot held)
    (((reuse_answer_iff x).mpr held).weaken (fun _ u => ⟨.bool false,u⟩)) R

/-- The fast implementation can replace the test even before a second
query to the hidden allocator. -/
theorem reuse_replace
    (held : P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h ∧
      wand (pt v .unit) (fun _ => False) h))) (k : Cmd Loc) :
    Triple P (reuseTest x ;; k) Q ↔ Triple P ([cmd| *x := #false] ;; k) Q :=
  replace_slot (by repeat' constructor) (reuse_shape x) (owns_slot held)
    ((reuse_answer_iff x).mpr held) k

/-- A client owns a slot pointing at a live record, with no fixed
record identity or contents for the group. It can frame an arbitrary
group and optimize away the test before an arbitrary continuation. -/
theorem check_records (x : Value Loc) (R : HCtx Loc) :
    let P := Upper (Atom (fun h => ∃ y v, hsep (pt x y) (pt y v) h))
    let B := Upper (Atom (hsep (pt x (.bool false)) (fun _ => True)))
    Triple (Sep P R) (reuseTest x) (Sep B R) ∧
      ∀ k D, Triple P (reuseTest x ;; k) D ↔ Triple P ([cmd| *x := #false] ;; k) D := by
  intro P B
  have held : P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h ∧
      wand (pt v .unit) (fun _ => False) h)) := by
    intro r m
    apply upper_atom.mpr
    intro h i
    obtain ⟨y,v,t⟩ := upper_atom.mp m i
    refine ⟨y,?_,(wand_pt_false ..).mpr ?_⟩
    · obtain ⟨s,f,d,g,a,_⟩ := t
      exact ⟨s,f,d,g,a,trivial⟩
    rintro p rfl
    rw [hsep_comm] at t
    have old : h.get p = some v := load_cell t
    simp [old]
  exact ⟨reuse_independent ((reuse_answer_iff x).mpr held) held R,
    fun k _ => reuse_replace held k⟩

/-- Overwriting the temporary pointer loses the allocated cell.
The answer is constant, but a second cell remains. -/
def losePointer (x : Value Loc) : Cmd Loc := [cmd| *x := alloc(#()) ;; *x := #false]

theorem lose_source : Source (fun ι : Fin 1 → Loc => losePointer (.loc (ι 0))) := by
  cmd_source

private theorem lose_eval {p : Loc} {h : Heap Loc} {v : Value Loc}
    (old : h.get p = some v) (a : Allocator Loc) (z) :
    losePointer (.loc p) h a z ↔ ∃ b, a.offers h b ∧
      z = some ((h.put b (some .unit)).put p (some (.bool false))) := by
  rw [losePointer,seq,extend_apply,Outcome.bind_mem]
  simp only [alloc,slot_val p old,val]
  constructor
  · rintro (⟨_,_,_,t⟩|⟨_,⟨b,m,t⟩,r⟩)
    · contradiction
    · cases Option.some.inj t
      exact ⟨b,m,by simpa [store,slot,val] using r⟩
  · rintro ⟨b,m,rfl⟩
    exact .inr ⟨_,⟨b,m,rfl⟩,by simp [store,val,slot]⟩

theorem lose_constant (x v : Value Loc) :
    Triple (Atom (pt x v)) (losePointer x)
      (Upper (Atom (hsep (pt x (.bool false)) (fun _ => True)))) := by
  apply Triple.strengthen (P := Upper (Atom (pt x v))) _ (fun r m => ⟨r,fun _ i => i,m⟩)
  apply each
  rintro _ ⟨p,rfl,rfl⟩ a
  simp only [lose_eval (Heap.get_cell p v)]
  obtain ⟨b,t⟩ := a.ready (Heap.cell p v)
  refine ⟨by simp,⟨_,b,t,rfl⟩,?_⟩
  rintro _ ⟨l,_,e⟩
  cases Option.some.inj e
  exact (cell_split p).mpr ⟨_,Heap.get_put _ p none,trivial,by rw [Heap.put_put]⟩

/-- Even if every run leaves exactly the same value in the slot, the
missing shape premise can defeat Common Frame. -/
theorem lose_no_common {p b : Loc} (pb : p ≠ b) (v : Value Loc) (Q : HCtx Loc) :
    let T := (Group.one Heap.emp).union (Group.one (Heap.cell b (.bool true)))
    ¬ Triple (Sep (Atom (pt (.loc p) v)) (· = T)) (losePointer (.loc p))
      (Lower (Sep Q (· = T))) := by
  let a := prefer (fun _ : Heap Loc => b)
  apply marker_no_common pb v (.bool true) _ a Q
  intro l _ g run
  let h := (Heap.cell p v).join l
  have old : h.get p = some v := Heap.join_owned (Heap.get_cell ..)
  obtain ⟨j,m,t⟩ := (lose_eval old a _).mp run
  cases Option.some.inj t
  rw [Heap.get_other _ _ pb.symm,Heap.get_put]
  simp only [Option.some.injEq,Value.bool.injEq,Bool.false_eq_true,iff_false]
  by_cases e : b = j
  · subst j; simp
  rw [Heap.get_other _ _ e]
  exact fun free => e ((prefer_free (pick := fun _ => b) free j).mp m).symm

/-- The shared-answer postcondition of independent_slot admits strictly
nested groups differing in their residual heaps. -/
theorem shared_not_tight {p q : Loc} (pq : p ≠ q) :
    ¬ Tight (Alt (fun w => Upper (Atom (hsep (pt (.loc p) w) (fun _ => True))))) := by
  let h := Heap.cell p .unit
  let f := Heap.cell q .unit
  let r := Group.one h
  let s := r.union (Group.one (h.join f))
  have one : hsep (pt (.loc p) .unit) (fun _ => True) h :=
    ⟨h,Heap.emp,Heap.disj_emp _,(Heap.join_emp _).symm,by simp [h],trivial⟩
  have two : hsep (pt (.loc p) .unit) (fun _ => True) (h.join f) :=
    ⟨h,f,cell_disjoint pq _ _,rfl,by simp [h],trivial⟩
  intro tight
  have eq : r = s :=
    tight ⟨.unit,upper_atom.mpr (by rintro _ rfl; exact one)⟩
      ⟨.unit,upper_atom.mpr (by rintro _ (rfl|rfl); exact one; exact two)⟩
      (fun _ i => .inl i)
  have bad : h.join f = h := show r.has (h.join f) from by rw [eq]; exact .inr rfl
  have k := congrArg (fun g => g.get q) bad
  simp [h,f,Heap.join,Heap.cell,Heap.get_other _ _ pq.symm] at k

end
end CSL.Cmd
