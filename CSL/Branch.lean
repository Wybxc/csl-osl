import CSL.Rules

namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {b : Value Loc → Bool} {c k : Comp Loc}
  {P W Q D : Ctx Loc}

def guardAt (b : Value Loc → Bool) (d : Bool) : Value Loc → HProp Loc := fun v _ => b v = d
def branch (b : Value Loc → Bool) (c k : Comp Loc) : Comp Loc :=
  input fun v => if b v then c else k

theorem Prog.branch (b : Value Loc → Bool) (t : Prog c) (u : Prog k) :
    Prog (branch b c k) := by
  apply Prog.input; intro v; split
  · exact t
  · exact u

theorem branch_true {x : Row Loc} (e : b x.1 = true) : branch b c k x = c x := by
  simp [branch,input,e]
theorem branch_false {x : Row Loc} (e : b x.1 = false) : branch b c k x = k x := by
  simp [branch,input,e]

theorem Triple.ifTrue (t : Triple P c Q) (e : P ⊢ᶜ Upper (Atom (guardAt b true))) (k : Comp Loc) :
    Triple P (branch b c k) Q :=
  t.congr fun _ p _ h => (branch_true (upper_atom.mp (e p) h)).symm

theorem Triple.ifFalse (t : Triple W k D) (e : W ⊢ᶜ Upper (Atom (guardAt b false))) (c : Comp Loc) :
    Triple W (branch b c k) D :=
  t.congr fun _ p _ h => (branch_false (upper_atom.mp (e p) h)).symm

def slices (b : Value Loc → Bool) (P W : Ctx Loc) :=
  Both (Cond (guardAt b true) P) (Cond (guardAt b false) W)

theorem cond_all {r : Cap Loc} {p : Value Loc → HProp Loc} (e : Cond p P r) (m : Upper (Atom p) r) : P r :=
  e r fun _ => ⟨fun h => ⟨h,upper_atom.mp m h⟩,fun h => h.1⟩

theorem cond_hit {r : Cap Loc} {p : Value Loc → HProp Loc} (e : Cond p P r) (m : Lower (Upper (Atom p)) r) :
    ∃ s : Cap Loc, (∀ x, s.has x ↔ r.has x ∧ row p x) ∧ Both P (Upper (Atom p)) s :=
  ⟨⟨_,lower_upper_atom.mp m⟩,fun _ => Iff.rfl,e _ (fun _ => Iff.rfl),
    upper_atom.mpr (fun _ h => h.2)⟩

theorem slices_plus {r : Cap Loc} (h : slices b P W r) (l : Lower (Upper (Atom (guardAt b true))) r)
    (g : Lower (Upper (Atom (guardAt b false))) r) :
    Plus (Both P (Upper (Atom (guardAt b true)))) (Both W (Upper (Atom (guardAt b false)))) r := by
  obtain ⟨s,e,p⟩ := cond_hit h.1 l
  obtain ⟨t,f,q⟩ := cond_hit h.2 g
  refine plus_iff.mpr ⟨s,t,?_,p,q⟩
  apply Group.ext; intro x
  change r.has x ↔ s.has x ∨ t.has x
  rw [e,f]; unfold row guardAt
  cases b x.1 <;> simp

/-- Empty slices carry no obligation. With two actual hits both sides
contribute a nonempty group, even when their return values coincide. -/
theorem Triple.branchBoth (t : Triple P c Q) (u : Triple W k D) (b : Value Loc → Bool) :
    Triple (Both (slices b P W) (Both (Lower (Upper (Atom (guardAt b true)))) (Lower (Upper (Atom (guardAt b false))))))
      (CSL.branch b c k) (Plus Q D) := by
  have l := t.strengthen (P' := Both P (Upper (Atom (guardAt b true)))) (fun _ h => h.1)
  have r := u.strengthen (P' := Both W (Upper (Atom (guardAt b false)))) (fun _ h => h.1)
  exact ((l.ifTrue (b := b) (fun _ h => h.2) k).plus
    (r.ifFalse (b := b) (fun _ h => h.2) c)).strengthen
      (fun _ h => slices_plus h.1 h.2.1 h.2.2)

theorem Triple.branch (t : Triple P c Q) (u : Triple W k D) (b : Value Loc → Bool) :
    Triple (slices b P W) (CSL.branch b c k) (fun r => Q r ∨ D r ∨ Plus Q D r) := by
  rintro X ⟨r,h,s⟩
  by_cases l : Lower (Upper (Atom (guardAt b true))) r
  · by_cases g : Lower (Upper (Atom (guardAt b false))) r
    · obtain ⟨z,m,q⟩ := (t.branchBoth u b).run h ⟨s,l,g⟩
      exact ⟨z,m,.inr (.inr q)⟩
    · have e : Upper (Atom (guardAt b true)) r := by
        apply upper_atom.mpr
        intro x hx
        cases a : b x.1
        · exact False.elim (g (lower_upper_atom.mpr ⟨x,hx,a⟩))
        · exact a
      have a := t.strengthen (P' := Both P (Upper (Atom (guardAt b true)))) (fun _ p => p.1)
      obtain ⟨z,m,q⟩ := (a.ifTrue (b := b) (fun _ p => p.2) k).run h ⟨cond_all s.1 e,e⟩
      exact ⟨z,m,.inl q⟩
  · have e : Upper (Atom (guardAt b false)) r := by
      apply upper_atom.mpr
      intro x hx
      cases a : b x.1
      · exact a
      · exact False.elim (l (lower_upper_atom.mpr ⟨x,hx,a⟩))
    have a := u.strengthen (P' := Both W (Upper (Atom (guardAt b false)))) (fun _ p => p.1)
    obtain ⟨z,m,q⟩ := (a.ifFalse (b := b) (fun _ p => p.2) c).run h ⟨cond_all s.2 e,e⟩
    exact ⟨z,m,.inr (.inl q)⟩

end
end CSL
