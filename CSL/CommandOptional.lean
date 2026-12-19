import CSL.CommandFiber
import CSL.Witness

/-! Check an optional exact contribution with an ordinary triple.
The second branch is used in the specification only. It can be skip
when entry and exit states are disjoint. Neither branch masks a fault. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : HCtx Loc} {F : HProp Loc} {c d : Cmd Loc}

/-- Each contributing occurrence must supply all of F. The premise
on the original group still provides safety and collective progress.
The upper precondition of the auxiliary test includes singletons. -/
theorem optional_atom (all : Triple P c (Upper (Atom F)))
    (other : Triple (Upper P) d (Upper (Atom (fun h => ¬ F h)))) :
    Triple (Upper P) (either c d) (Cond F (Atom F)) ↔
      ∀ s, P s → ∀ h, s.has h → ∀ a g, c h a (some g) → ∀ y, F y → c h a (some y) := by
  have shape (s : Group (Heap Loc)) (p : P s) (h) (i : s.has h) (a) :
      ¬ c h a none ∧ ∀ g, c h a (some g) → F g := by
    obtain ⟨u,obs,ok⟩ := all.run (spread_sees _) p
    have j : spread s a (some h) := ⟨h,i,rfl⟩
    exact ⟨step_safe obs j,fun g r =>
      upper_atom.mp ok ((exit_iff obs g).mpr ⟨a,h,j,r⟩)⟩
  constructor
  · intro t s p h i a g run y f
    have one : Upper P (Group.one h) := ⟨s,by rintro _ rfl; exact i,p⟩
    obtain ⟨u,obs,ok⟩ := t.test a h one
    have l : u.has g := (obs.mem g).mp ((either_eval ..).mpr (.inl run))
    let part : Group (Heap Loc) := ⟨fun j => u.has j ∧ F j,g,l,(shape s p h i a).2 g run⟩
    have j := ((ok part (fun _ => Iff.rfl)) y).mpr f
    rcases (either_eval ..).mp ((obs.mem y).mpr j.1) with answer | impossible
    · exact answer
    obtain ⟨v,seen,away⟩ := other.test a h one
    exact False.elim (upper_atom.mp away ((seen.mem y).mp impossible) f)
  · rintro complete X ⟨r,obs,m⟩
    obtain ⟨u,out,away⟩ := other.run obs m
    obtain ⟨s,sub,p⟩ := m
    obtain ⟨g,j⟩ := u.live
    obtain ⟨a,h,i,run⟩ := (exit_iff out g).mp j
    let z : Group (Heap Loc) :=
      ⟨fun y => ∃ δ x, X δ (some x) ∧ either c d x δ (some y),
       g,a,h,i,(either_eval ..).mpr (.inr run)⟩
    refine ⟨z,sees_extend obs ?_ (fun _ => Iff.rfl),?_⟩
    · intro δ x t e
      exact ((either_eval ..).mp e).elim (shape s p x (sub (seen obs t)) δ).1
        (step_safe out t)
    intro v part y
    rw [part]
    refine ⟨And.right,fun f => ⟨?_,f⟩⟩
    obtain ⟨w,l⟩ := v.live
    obtain ⟨⟨δ,x,t,e⟩,fw⟩ := (part w).mp l
    rcases (either_eval ..).mp e with answer | impossible
    · exact ⟨δ,x,t,(either_eval ..).mpr
        (.inl (complete s p x (sub (seen obs t)) δ w answer y f))⟩
    · exact False.elim (upper_atom.mp away ((exit_iff out w).mpr ⟨δ,x,t,impossible⟩) fw)

end
end CSL.Cmd
