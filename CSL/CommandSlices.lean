import CSL.CommandFiber
import CSL.CommandFootprint
import CSL.CommandIndirect

/-! Use one command on a group whose active cases are unknown.
Read back entire output slices. Each occupied input slice needs a
contract, but no unused case needs a progress witness. -/
namespace CSL.Cmd
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {c : Cmd Loc}
  {P : HCtx Loc} {A B : I → HCtx Loc}

/-- Apply input sum to the cases that actually occur. A postcondition
of a case may itself require joint witnesses. The output test recovers
the *entire* case, so no closure of B under unions is used. -/
theorem slices (F G : I → HProp Loc)
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ i, F i h)))
    (pre : ∀ i, P ⊢ᶜ Cond (F i) (A i))
    (call : ∀ i, Triple (A i) c (B i))
    (read : ∀ i, B i ⊢ᶜ Upper (Atom (fun h => ∀ j, G j h ↔ i = j))) :
    Triple P c (Both (Upper (Atom (fun h => ∃ i, G i h)))
      (AllOf fun i => Cond (G i) (B i))) := by
  rintro X ⟨r,obs,p⟩
  let J := {i : I // ∃ h, r.has h ∧ F i h}
  haveI : Nonempty J := by
    obtain ⟨h,m⟩ := r.live
    obtain ⟨i,f⟩ := upper_atom.mp (cover p) m
    exact ⟨i,h,m,f⟩
  let piece (j : J) : Group (Heap Loc) := ⟨fun h => r.has h ∧ F j.val h,j.property⟩
  have split : SumOf (fun j : J => A j.val) r := by
    refine ⟨piece,Group.ext ?_,fun j => pre j.val p _ (fun _ => Iff.rfl)⟩
    intro h
    constructor
    · intro m
      obtain ⟨i,f⟩ := upper_atom.mp (cover p) m
      exact ⟨⟨i,h,m,f⟩,m,f⟩
    · rintro ⟨_,m,_⟩
      exact m
  obtain ⟨_,out,v,rfl,post⟩ := (Triple.sumOf (A := fun j : J => A j.val)
    (B := fun j => B j.val) (fun j => call j.val)).run obs split
  have key (j : J) {h} (m : (v j).has h) (i : I) : G i h ↔ j.val = i :=
    upper_atom.mp (read j.val (post j)) m i
  refine ⟨_,out,upper_atom.mpr ?_,?_⟩
  · rintro h ⟨j,m⟩
    exact ⟨_,(key j m _).mpr rfl⟩
  · intro i s eq
    obtain ⟨h,m⟩ := s.live
    obtain ⟨⟨j,u⟩,g⟩ := (eq h).mp m
    have e := (key j u i).mp g
    subst i
    have same : s = v j := by
      apply Group.ext
      intro y
      rw [eq y]
      constructor
      · rintro ⟨⟨l,n⟩,a⟩
        have z : l = j := Subtype.ext ((key l n _).mp a)
        exact z ▸ n
      · intro n
        exact ⟨⟨j,n⟩,(key j n _).mpr rfl⟩
    rw [same]
    exact post j


/-- An installed descriptor holds the actual argument. The library
can vary its result relation with that argument. One expansion works
for any mix of descriptors, with no fixed list of active destinations. -/
theorem descriptor_slices {run : Cmd Loc} {k : Loc → Cmd Loc}
    (d : Loc) (F : Loc → HProp Loc) (Q : Loc → HCtx Loc)
    (made : ∀ t, Program (k t))
    (via : ∀ t, agrees (Heap.cell d (.loc t)) (k t) run)
    (contract : ∀ t, Triple (Upper (Atom (F t))) (k t) (Q t)) :
    let D := fun t => pt (.loc d) (.loc t)
    let G := fun t (h : Heap Loc) => h.get d = some (.loc t)
    Triple (Upper (Atom (fun h => ∃ t, hsep (F t) (D t) h))) run
      (Both (Upper (Atom (fun h => ∃ t, G t h)))
        (AllOf fun t => Cond (G t) (Resource (D t) (Q t)))) := by
  intro D G
  let A := fun t => Upper (Atom (hsep (F t) (D t)))
  apply slices (A := A) (fun t => hsep (F t) (D t)) G (fun _ p => p)
  · intro _ _ _ s part
    exact upper_atom.mpr fun h u => ((part h).mp u).2
  · intro t
    unfold A
    rw [← resource_upper_atom]
    apply (frame_rewrite (made t) (contract t) (d := run) (F := D t) ?_).1
    intro f v
    unfold D at v
    rw [pt_loc] at v
    subst f
    exact via t
  · rintro t _ ⟨_,_,cover,_⟩
    apply upper_atom.mpr
    intro h m u
    have z := cover h m
    rw [hsep_comm] at z
    have read : h.get d = some (.loc t) := load_cell z
    simp [G,read]

end
end CSL.Cmd
