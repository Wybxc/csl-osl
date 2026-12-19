import CSL.CommandFrame
import CSL.Witness

/-! Single-slot implementations with arbitrary private computation.
The second contract observes the slot on the whole client group.
No determinism, choice of an implementation, or restriction on the
functional postcondition is required by the client rule. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {x : Value Loc} {c : Cmd Loc} {P Q : HCtx Loc}

/-- The denotation of a known response is just a write. The actual
local input for the single-cell contract uses the background-adjusted
allocator, so this identifies each policy component separately. -/
private theorem slot_write {w : Value Loc} {h : Heap Loc} (hc : Program c)
    (slot : ∀ v, Triple (Atom (pt x v)) c (Upper (Atom (fun h => ∃ w, pt x w h))))
    (owns : ∃ v, hsep (pt x v) (fun _ => True) h)
    (answer : ∀ a g, c h a (some g) → hsep (pt x w) (fun _ => True) g) :
    c h = store (val x) (val w) h := by
  obtain ⟨v,_,f,d,rfl,⟨p,rfl,rfl⟩,_⟩ := owns
  have clear := (d p).resolve_left (by simp)
  have old : ((Heap.cell p v).join f).get p = some v := Heap.join_owned (Heap.get_cell ..)
  funext a z; apply propext
  have write : ((Heap.cell p v).join f).put p (some w) = (Heap.cell p w).join f := by
    rw [Heap.put_join clear]
    simp [Heap.cell]
  simp only [store,slot_val p old,val,Option.bind_eq_bind,Option.bind_some,Option.pure_def,write]
  obtain ⟨o,k,post⟩ := (slot v).test (a.down f) (Heap.cell p v) (by rw [pt_loc,atom_one])
  obtain ⟨_,eq⟩ := hc.simulates a (Heap.cell p v) f d k.safe
  have fixed (l) (i : o.has l) : l = Heap.cell p w := by
    obtain ⟨w',p'⟩ := upper_atom.mp post i
    rw [pt_loc] at p'
    subst l
    have run := (eq _).mpr ⟨_,(k.mem _).mpr i,rfl⟩
    have held : ((Heap.cell p w').join f).get p = some w :=
      load_cell (answer a _ run)
    have e := Option.some.inj ((Heap.join_owned (f := f) (Heap.get_cell p w')).symm.trans held)
    exact congrArg (Heap.cell p) e
  rw [eq]
  constructor
  · rintro ⟨l,i,rfl⟩
    rw [fixed l ((k.mem _).mp i)]
  · rintro rfl
    obtain ⟨l,i⟩ := o.live
    exact ⟨_,(k.mem _).mpr i,by rw [fixed l i]⟩

/-- A single cell is the entire input and output of the library.
If all possible replies in the larger group agree on the new content,
the residual heap fixes the rest of each result. The shared-content
postcondition need not be tight. -/
theorem independent_slot (t : Triple P c Q) (hc : Program c)
    (slot : ∀ v, Triple (Atom (pt x v)) c (Upper (Atom (fun h => ∃ w, pt x w h))))
    (owns : P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h)))
    (answer : Triple P c (Alt (fun w => Upper (Atom (hsep (pt x w) (fun _ => True))))))
    (R : HCtx Loc) : Triple (Sep P R) c (Sep Q R) := by
  apply independent_on t hc _ R
  intro r u h m
  obtain ⟨s,y,w,b⟩ := answer.run (spread_sees r) u
  have eq := slot_write hc slot (upper_atom.mp (owns u) m)
    (w := w) (fun a g run => upper_atom.mp b ((exit_iff y g).mpr ⟨a,h,⟨h,m,rfl⟩,run⟩))
  rw [eq]
  exact fun _ _ => rfl

/-- For a specified common answer, even a suffix sensitive to the
hidden policy can replace this call by the corresponding assignment.
The assignment on the right is a semantic reference for arbitrary w.
It is source code only when its operands are admissible. -/
theorem replace_slot {w : Value Loc} (hc : Program c)
    (slot : ∀ v, Triple (Atom (pt x v)) c (Upper (Atom (fun h => ∃ w, pt x w h))))
    (owns : P ⊢ᶜ Upper (Atom (fun h => ∃ v, hsep (pt x v) (fun _ => True) h)))
    (answer : Triple P c (Upper (Atom (hsep (pt x w) (fun _ => True)))))
    (k : Cmd Loc) :
    Triple P (c ;; k) Q ↔ Triple P (store (val x) (val w) ;; k) Q := by
  have same : ∀ ⦃r⦄, P r → ∀ ⦃h⦄, r.has h → (c ;; k) h = (store (val x) (val w) ;; k) h := by
    intro r u h m
    obtain ⟨s,y,b⟩ := answer.run (spread_sees r) u
    have eq := slot_write hc slot (upper_atom.mp (owns u) m)
      (w := w) (fun a g run => upper_atom.mp b ((exit_iff y g).mpr ⟨a,h,⟨h,m,rfl⟩,run⟩))
    rw [seq,seq,eq]
  exact ⟨fun t => t.congr same,fun t => t.congr (fun _ u _ m => (same u m).symm)⟩

end
end CSL.Cmd
