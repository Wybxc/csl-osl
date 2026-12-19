import CSL.CommandReceiptRoute
import CSL.CommandMarked

/-! Which log property survives when the status-slot pointer disappears?
The visible log still distinguishes an attempt from its absence. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

/-- The entire log after dropping the status storage. -/
def recorded (x : Value Loc) : HCtx Loc :=
  let tried := fun h => ∃ b, pt x (.bool b) h
  Both (Upper (Atom (fun h => pt x .unit h ∨ tried h)))
    (Cond tried (Lower (Upper (Atom (pt x (.bool true))))))

/-- Moving the clean status cell to the left of resource action
preserves the original joint assertion, in both directions. -/
theorem recorded_with (x z : Value Loc) :
    Resource (pt z .unit) (recorded x) = retryEvidence x z := by
  let F := pt z .unit
  let A := fun h => ∃ b, pt x (.bool b) h
  let H := fun h => pt x .unit h ∨ A h
  let event := fun h => ∃ b, hsep (pt x (.bool b)) F h
  have form : hsep H F = (fun g => hsep (pt x .unit) F g ∨ event g) := by
    funext g
    apply propext
    constructor
    · rintro ⟨h,f,cut,rfl,(v|⟨b,v⟩),w⟩
      · exact .inl ⟨h,f,cut,rfl,v,w⟩
      · exact .inr ⟨b,h,f,cut,rfl,v,w⟩
    · rintro (⟨h,f,cut,rfl,v,w⟩|⟨b,h,f,cut,rfl,v,w⟩)
      · exact ⟨h,f,cut,rfl,.inl v,w⟩
      · exact ⟨h,f,cut,rfl,.inr ⟨b,v⟩,w⟩
  have read (h f : Heap Loc) (m : H h) (w : F f) (cut : h.disj f) (v : Value Loc) :
      hsep (pt x v) F (h.join f) ↔ pt x v h := by
    refine ⟨fun model => ?_,fun i => ⟨h,f,cut,rfl,i,w⟩⟩
    have haveVal : ∃ u, pt x u h := by
      rcases m with i|⟨_,i⟩ <;> exact ⟨_,i⟩
    obtain ⟨u,i⟩ := haveVal
    have eq := Option.some.inj ((load_cell model).symm.trans
      (load_cell (show hsep (pt x u) F (h.join f) from ⟨h,f,cut,rfl,i,w⟩)))
    exact eq.symm ▸ i
  change Resource F (Both (Upper (Atom H)) (Cond A (Lower (Upper (Atom (pt x (.bool true))))))) = _
  rw [resource_cond_hit (A' := event) (B' := hsep (pt x (.bool true)) F) ?_,
    resource_upper_atom,form]
  · rfl
  · intro s p h i f w cut
    have bit := read h f (upper_atom.mp p i) w cut
    exact ⟨exists_congr (fun b => bit (.bool b)),bit _⟩

/-- A real attempt belongs to a contributing group; that very
contribution already supplies a success. -/
theorem recorded_fusion (x : Value Loc) : Fusion (recorded x) ⊢ᶜ recorded x := by
  rintro _ ⟨J,inst,u,rfl,e⟩
  letI : Nonempty J := inst
  refine ⟨upper_atom.mpr ?_,cond_hit_iff.mpr ?_⟩
  · rintro h ⟨j,i⟩
    exact upper_atom.mp (e j).1 i
  · intro hit
    obtain ⟨h,⟨j,i⟩,event⟩ := lower_upper_atom.mp hit
    obtain ⟨g,m,both⟩ := lower_upper_atom.mp ((cond_hit_iff.mp (e j).2)
      (lower_upper_atom.mpr ⟨h,i,event⟩))
    exact lower_upper_atom.mpr ⟨g,⟨j,m⟩,both⟩


/-- Merge the actual destination slices before returning the cells.
The global witness still has to be from an attempted retry. -/
theorem forget_destinations (x : Value Loc) (d : Loc) :
    logsBySlot x d ⊢ᶜ Resource (statusSlot d) (recorded x) := by
  intro s m
  apply resource_mono (recorded_fusion x)
  rw [resource_fusion]
  let J := {t : Loc // ∃ h, s.has h ∧ h.get d = some (.loc t)}
  haveI : Nonempty J := by
    obtain ⟨h,i⟩ := s.live
    obtain ⟨t,j⟩ := upper_atom.mp m.1 i
    exact ⟨t,h,i,j⟩
  let part := fun j : J =>
    (⟨fun h => s.has h ∧ h.get d = some (.loc j.val),j.property⟩ : Group (Heap Loc))
  refine ⟨J,inferInstance,part,Group.ext ?_,?_⟩
  · intro h
    constructor
    · intro i
      obtain ⟨t,j⟩ := upper_atom.mp m.1 i
      exact ⟨⟨t,h,i,j⟩,i,j⟩
    · rintro ⟨_,i,_⟩; exact i
  · intro j
    have localLog := m.2 j.val (part j) (fun _ => Iff.rfl)
    rw [← recorded_with,resource_comp] at localLog
    apply resource_left _ localLog
    rintro _ ⟨a,b,cut,e,u,v⟩
    exact ⟨j.val,a,b,cut,e,u,.unit,v⟩

/-- The client may forget the address after checking each destination.
One unit cell is returned to the caller; no issued receipt stays live. -/
theorem return_status (x : Value Loc) (d : Loc) :
    let z := Value.loc d
    Triple (logsBySlot x d) [cmd| free(*z) ;; *z := #()] (retryEvidence x z) := by
  intro z
  rw [← recorded_with]
  exact (close_frame z .unit (recorded x)).strengthen (forget_destinations x d)

end
end CSL.Cmd.Settlement
