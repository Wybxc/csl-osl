import CSL.Triple

namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {I : Type}

section
variable {S : Type} {P Q W D : Group S → Prop} {c : Comp Loc S}

section Indexed
variable [Nonempty I] {A B : I → Group S → Prop}

theorem Triple.choice {k : I → Comp Loc S} (t : ∀ i, Triple P (k i) (B i)) :
    Triple P (CSL.choice k) (SumOf B) := by
  rintro X ⟨r,h,p⟩
  obtain ⟨s,u⟩ := Classical.axiomOfChoice (fun i => (t i).run h p)
  refine ⟨Group.merge s,sees_extend h ?_ ?_,s,rfl,fun i => (u i).2⟩
  · rintro a x hx ⟨i,bad⟩
    exact step_safe (u i).1 hx bad
  · intro y; constructor
    · rintro ⟨i,hy⟩
      obtain ⟨a,x,hx,e⟩ := (exit_iff (u i).1 y).mp hy
      exact ⟨a,x,hx,i,e⟩
    · rintro ⟨a,x,hx,i,e⟩
      exact ⟨i,(exit_iff (u i).1 y).mpr ⟨a,x,hx,e⟩⟩

theorem Triple.sumOf (t : ∀ i, Triple (A i) c (B i)) :
    Triple (SumOf A) c (SumOf B) := by
  rintro X ⟨_,h,r,rfl,p⟩
  have hi (i) := restrict_sees h (show r i ≤ Group.merge r from fun _ hx => ⟨i,hx⟩)
  obtain ⟨s,u⟩ := Classical.axiomOfChoice (fun i => (t i).run (hi i) (p i))
  refine ⟨Group.merge s,sees_extend h ?_ ?_,s,rfl,fun i => (u i).2⟩
  · intro a x hx
    obtain ⟨i,hxi⟩ := seen h hx
    exact step_safe (u i).1 ((restrict_mem ..).mpr ⟨hx,hxi⟩)
  · intro y; constructor
    · rintro ⟨i,hy⟩
      obtain ⟨a,x,hx,e⟩ := (exit_iff (u i).1 y).mp hy
      exact ⟨a,x,restrict_sub _ _ hx,e⟩
    · rintro ⟨a,x,hx,e⟩
      obtain ⟨i,hxi⟩ := seen h hx
      exact ⟨i,(exit_iff (u i).1 y).mpr ⟨a,x,(restrict_mem ..).mpr ⟨hx,hxi⟩,e⟩⟩

end Indexed

theorem Triple.fusion (t : Triple P c Q) : Triple (Fusion P) c (Fusion Q) := by
  rintro X ⟨r,h,J,l,s,e,p⟩
  letI : Nonempty J := l
  obtain ⟨u,k,b,w,q⟩ := (Triple.sumOf (A := fun _ : J => P)
    (B := fun _ => Q) (fun _ => t)).run h ⟨s,e,p⟩
  exact ⟨u,k,J,l,b,w,q⟩

def either (c k : Comp Loc S) : Comp Loc S := choice (fun b => cond b c k)

theorem either_eval (c k : Comp Loc S) (x : S) (a : Allocator Loc) (z) :
    either c k x a z ↔ c x a z ∨ k x a z := by
  constructor
  · rintro ⟨b,h⟩; cases b
    · exact .inr h
    · exact .inl h
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

theorem Prog.either {c k : Comp Loc} (h : Prog c) (g : Prog k) : Prog (either c k) := by
  apply Prog.choice; intro b; cases b
  · exact g
  · exact h

theorem Triple.either {k : Comp Loc S} (t : Triple P c Q) (u : Triple P k D) :
    Triple P (CSL.either c k) (Plus Q D) := by
  unfold Plus CSL.either
  apply Triple.choice; intro b; cases b
  · exact u
  · exact t

theorem Triple.plus (t : Triple P c Q) (u : Triple W c D) :
    Triple (Plus P W) c (Plus Q D) := by
  unfold Plus
  apply Triple.sumOf; intro b; cases b
  · exact u
  · exact t

/-- The two bounds can vary both the visible input and the program.
The larger computation checks faults. The smaller supplies progress. -/
theorem Triple.bounds_of_below {k l : Comp Loc S} (t : Triple P k Q) (u : Triple W l D)
    (up : Below c k) (down : Below l c) :
    Triple (Both (Upper P) (Lower W)) c (Both (Upper Q) (Lower D)) := by
  rintro X ⟨r,h,⟨big,b,p⟩,small,d,w⟩
  obtain ⟨hi,k,q⟩ := t.run (spread_sees big) p
  obtain ⟨lo,g,z⟩ := u.run (restrict_sees h d) w
  have safe := safe_extend (c := c) h
    (fun _ _ hx bad => step_safe k (sub_spread h b hx) (up _ _ _ bad))
  have live : ∃ y, observe (extend c X) (some y) := by
    obtain ⟨y,hy⟩ := lo.live
    obtain ⟨a,x,hx,v⟩ := (exit_iff g _).mp hy
    exact ⟨y,a,step.mpr ⟨x,restrict_sub _ _ hx,down x a _ v⟩⟩
  let out : Group S := ⟨_,live⟩
  have o : Sees (extend c X) out := ⟨safe,fun _ => Iff.rfl⟩
  exact ⟨_,o,⟨hi,up.exits (sub_spread h b) o k,q⟩,lo,down.exits (restrict_sub _ _) g o,z⟩

theorem Triple.bounds (t : Triple P c Q) (u : Triple W c D) :
    Triple (Both (Upper P) (Lower W)) c (Both (Upper Q) (Lower D)) :=
  t.bounds_of_below u (Below.refl _) (Below.refl _)

theorem Triple.focus (t : Triple P c Q) (u : Triple W c D) :
    Triple (Both P (Lower W)) c (Both Q (Lower D)) := by
  rintro X ⟨r,h,p,s,d,w⟩
  obtain ⟨hi,k,q⟩ := t.run h p
  obtain ⟨lo,g,z⟩ := u.run (restrict_sees h d) w
  exact ⟨hi,k,q,lo,exits_mono (restrict_sub _ _) g k,z⟩

/-- Focus on a lower bound twice only needs one actual subgroup. This
includes the usual case where W and D are upper bounds on atoms. -/
theorem Triple.focusLower (t : Triple P c Q)
    (need : P ⊢ᶜ Lower W) (u : Triple W c (Lower D)) :
    Triple P c (Both Q (Lower D)) := by
  refine (t.focus u).consequence (fun _ h => ⟨h,need h⟩) ?_
  rintro _ ⟨h,_,d,s,l,m⟩
  exact ⟨h,s,Group.incl_trans l d,m⟩

/-- Replacing code is sound when every possible execution at an input
agrees, including all faults. Useful for value dispatch and loop unfolding. -/
theorem Triple.congr {k : Comp Loc S} (t : Triple P c Q)
    (e : ∀ ⦃r⦄, P r → ∀ ⦃x⦄, r.has x → c x = k x) :
    Triple P k Q := by
  rintro X ⟨r,h,p⟩
  have eq : extend c X = extend k X := by
    funext a z; apply propext
    simp only [extend_apply,Outcome.bind_mem]
    apply or_congr Iff.rfl
    apply exists_congr; intro x
    constructor
    · rintro ⟨hx,b⟩; exact ⟨hx,by rw [← e p (seen h hx)]; exact b⟩
    · rintro ⟨hx,b⟩; exact ⟨hx,by rw [e p (seen h hx)]; exact b⟩
  rw [← eq]; exact t.run h p

end

variable {P Q : Ctx Loc}

theorem Triple.inputAt {k : Value Loc → Comp Loc} {v : Value Loc}
    (t : Triple P (k v) Q) (e : P ⊢ᶜ Upper (Atom (fun w _ => w = v))) :
    Triple P (input k) Q :=
  t.congr (by
    intro r p x hx
    have eq : x.1 = v := upper_atom.mp (e p) hx
    unfold input; rw [eq])

end
end CSL
