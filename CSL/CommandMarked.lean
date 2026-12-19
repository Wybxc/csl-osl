import CSL.CommandSlices

/-! A client can read an event and a success marker from the local
part alone. Relating hits only needs that every local heap occurs
and that the tests have the same answers on legal combinations. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : HCtx Loc} {A B F : HProp Loc}
  {s : Group (Heap Loc)}

theorem cond_hit_iff :
    Cond A (Lower (Upper (Atom B))) s ↔
      (Lower (Upper (Atom A)) s →
        Lower (Upper (Atom (fun h => A h ∧ B h))) s) := by
  constructor
  · intro cond hit
    let u : Group (Heap Loc) := ⟨fun h => s.has h ∧ A h,lower_upper_atom.mp hit⟩
    obtain ⟨g,⟨i,a⟩,b⟩ := lower_upper_atom.mp (cond u (fun _ => Iff.rfl))
    exact lower_upper_atom.mpr ⟨g,i,a,b⟩
  · intro step u part
    obtain ⟨h,i⟩ := u.live
    obtain ⟨g,j,a,b⟩ := lower_upper_atom.mp (step (lower_upper_atom.mpr ⟨h,(part h).mp i⟩))
    exact lower_upper_atom.mpr ⟨g,(part g).mpr ⟨j,a⟩,b⟩

/-- For a readable event and success test, checking the local group
or the combined group gives the same conditional obligation. This
does not distribute resource action over arbitrary conjunctions. -/
theorem resource_cond_hit {A' B' : HProp Loc}
    (read : ∀ u, P u → ∀ h, u.has h → ∀ f, F f → h.disj f →
      (A' (h.join f) ↔ A h) ∧ (B' (h.join f) ↔ B h)) :
    Resource F (Both P (Cond A (Lower (Upper (Atom B))))) =
      Both (Resource F P) (Cond A' (Lower (Upper (Atom B')))) := by
  funext r
  apply propext
  have same (u : Group (Heap Loc)) (p : P u)
      (cover : ∀ g, r.has g → hsep u.has F g)
      (give : ∀ h, u.has h → ∃ f, h.disj f ∧ F f ∧ r.has (h.join f)) :
      Cond A (Lower (Upper (Atom B))) u ↔ Cond A' (Lower (Upper (Atom B'))) r := by
    have lift (G H : HProp Loc)
        (test : ∀ h, u.has h → ∀ f, F f → h.disj f → (H (h.join f) ↔ G h)) :
        Lower (Upper (Atom H)) r ↔ Lower (Upper (Atom G)) u := by
      rw [lower_upper_atom,lower_upper_atom]
      constructor
      · rintro ⟨g,i,v⟩
        obtain ⟨h,f,d,rfl,m,w⟩ := cover g i
        exact ⟨h,m,(test h m f w d).mp v⟩
      · rintro ⟨h,m,v⟩
        obtain ⟨f,d,w,j⟩ := give h m
        exact ⟨_,j,(test h m f w d).mpr v⟩
    rw [cond_hit_iff,cond_hit_iff,lift A A' (fun h i f j d => (read u p h i f j d).1)]
    exact iff_of_eq (by
      rw [lift (fun h => A h ∧ B h) (fun z => A' z ∧ B' z) (fun h i f j d =>
        and_congr (read u p h i f j d).1 (read u p h i f j d).2)])
  constructor
  · rintro ⟨u,⟨p,t⟩,cover,give⟩
    exact ⟨⟨u,p,cover,give⟩,(same u p cover give).mp t⟩
  · rintro ⟨⟨u,p,cover,give⟩,t⟩
    exact ⟨u,⟨p,(same u p cover give).mpr t⟩,cover,give⟩

end
end CSL.Cmd
