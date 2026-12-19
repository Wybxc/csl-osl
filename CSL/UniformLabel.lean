import CSL.Hiding
import CSL.Coverage

/-! Which return value can supply a required hit? This is a test for
recombining columns at a given support. It concerns the public tail
triple and does not presuppose the existence of a cut. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {M : Ctx Loc} {g : Comp Loc}
  {q w : Value Loc → HProp Loc}

/-- If every label can miss the target in some legal table, select a
missing column for each label. They form a single counterexample. -/
theorem forces_recombine_iff
    (fixed : ∀ r s, M r → M s → ∀ v, (∃ h, r.has (v,h)) ↔ ∃ h, s.has (v,h)) :
    Forces (recombine M) g w ↔
      ∃ v, ∀ r, M r → ∃ h, r.has (v,h) ∧
        ∀ a, ∃ y, g (v,h) a (some y) ∧ row w y := by
  constructor
  · intro good
    apply Classical.byContradiction; intro bad
    have no (v : Value Loc) : ∃ r, M r ∧ ¬ ∃ h, r.has (v,h) ∧
        ∀ a, ∃ y, g (v,h) a (some y) ∧ row w y := by
      apply Classical.byContradiction; intro all
      exact bad ⟨v,fun r m => Classical.byContradiction fun e => all ⟨r,m,e⟩⟩
    obtain ⟨s,k⟩ := Classical.axiomOfChoice no
    let r : Cap Loc := ⟨fun x => (s x.1).has x,by
      obtain ⟨⟨v,h⟩,e⟩ := (s .unit).live
      obtain ⟨f,u⟩ := (fixed _ _ (k .unit).1 (k v).1 v).mp ⟨h,e⟩
      exact ⟨(v,f),u⟩⟩
    have mix : recombine M r := fun v _ =>
      ⟨s v,(k v).1,fun z => fixed _ _ (k z).1 (k v).1 z,fun _ => Iff.rfl⟩
    obtain ⟨⟨v,h⟩,u,t⟩ := good mix
    exact (k v).2 ⟨h,u,t⟩
  · rintro ⟨v,good⟩ r m
    obtain ⟨⟨x,h⟩,u⟩ := r.live
    obtain ⟨s,k,dom,_⟩ := m x ⟨h,u⟩
    obtain ⟨f,t,_⟩ := good s k
    obtain ⟨z,d,_,col⟩ := m v ((dom v).mpr ⟨f,t⟩)
    obtain ⟨b,e,p⟩ := good z d
    exact ⟨(v,b),(col b).mpr e,p⟩

private theorem fixed_hit_iff (bound : BoundedBy M g q) {r} (m : M r) (v : Value Loc) :
    ((∃ h, r.has (v,h)) ∧ Triple (UnitAtom fun h => r.has (v,h))
      (constVal v ;; g) (Lower (Upper (Atom w)))) ↔
    ∃ h, r.has (v,h) ∧ ∀ a, ∃ y, g (v,h) a (some y) ∧ row w y := by
  rw [Triple.fixed_arg]
  constructor
  · rintro ⟨⟨h,t⟩,call⟩
    let u : Cap Loc := ⟨fun x => x.1 = v ∧ r.has (v,x.2),⟨(v,h),rfl,t⟩⟩
    obtain ⟨⟨x,b⟩,⟨e,d⟩,p⟩ := call.forces (fun _ e => e) (r := u) (fun _ => Iff.rfl)
    change x = v at e; subst x
    exact ⟨b,d,p⟩
  · rintro ⟨h,t,p⟩
    refine ⟨⟨h,t⟩,(Triple.of_bound_hit (q := q) ?_ ?_).weaken (fun _ z => z.2)⟩
    · intro s e x u
      obtain ⟨a,d⟩ := (e x).mp u
      change x.1 = v at a
      exact bound m (x := x) (by change r.has (x.1,x.2); rw [a]; exact d)
    · exact fun _ e => ⟨(v,h),(e _).mpr ⟨rfl,t⟩,p⟩

/-- An ordinary upper-bound triple suffices on the real tables.
For each required hit a single present label must work on all of them.
Its precondition is the exact heap group at that label. Other labels
may be silent. There is no requirement of a common heap witness. -/
theorem recombined_targets_iff [Nonempty I] (W : I → Value Loc → HProp Loc)
    (fixed : ∀ r s, M r → M s → ∀ v, (∃ h, r.has (v,h)) ↔ ∃ h, s.has (v,h)) :
    Triple (recombine M) g
      (Both (Upper (Atom q)) (AllOf fun i => Lower (Upper (Atom (W i))))) ↔
    Triple M g (Upper (Atom q)) ∧ ∀ i, ∃ v, ∀ r, M r →
      (∃ h, r.has (v,h)) ∧
      Triple (UnitAtom fun h => r.has (v,h)) (constVal v ;; g) (Lower (Upper (Atom (W i)))) := by
  constructor
  · intro t
    have u := (t.weaken (fun _ h => h.1)).strengthen (to_recombine M)
    refine ⟨u,?_⟩
    intro i
    obtain ⟨v,h⟩ := (forces_recombine_iff fixed).mp
      (t.forces fun _ p => p.2 i)
    exact ⟨v,fun r m => (fixed_hit_iff (u.boundedBy (fun _ e => e)) m v).mpr (h r m)⟩
  · rintro ⟨u,all⟩
    have b := u.boundedBy (fun _ h => h)
    apply (coverage_iff W).mpr
    constructor
    · intro r m x e
      obtain ⟨s,h,_,c⟩ := m x.1 ⟨x.2,e⟩
      exact b h ((c x.2).mp e)
    · intro i
      obtain ⟨v,h⟩ := all i
      exact (forces_recombine_iff fixed).mpr
        ⟨v,fun r m => (fixed_hit_iff b m v).mp (h r m)⟩

end
end CSL
