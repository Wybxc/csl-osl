import CSL.PublicCut
import CSL.Lift
import CSL.Admission

/-! Downward closed contracts and required hits at a public cut.
Upper bounds constrain whole results, including relations between
different rows. A hit needs one robust contributor, which can be
different for each target. -/
namespace CSL
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {P M Q : Ctx Loc} {f g : Comp Loc}
  {X Y : Collect Loc} {r s m : Cap Loc} {W : Value Loc → HProp Loc}

/-- If the actual first stage could produce all these rows, then
putting them under different policies cannot introduce a fault or
normal exit beyond the full execution on the same visible entrance.
Only an upper bound is inferred, never a witness of progress. -/
theorem Prog.reindex_bound (hf : Prog f) (hg : Prog g) (h : Sees X r)
    (first : Sees (extend f X) m) (other : Sees Y s) (sub : s ≤ m)
    {z} (out : observe (extend g Y) z) :
    observe (extend (f ;; g) (spread r)) z := by
  obtain ⟨a,t⟩ := out
  rcases (Outcome.bind_mem (Y a) (fun y => g y a) z).mp t with ⟨_,bad⟩|⟨y,u,v⟩
  · exact False.elim (other.safe ⟨a,bad⟩)
  obtain ⟨b,x,hx,xy⟩ := (exit_iff first y).mp (sub (seen other u))
  rw [extend_seq]
  refine ⟨.allFree,?_⟩
  rw [extend_apply,Outcome.bind_mem]
  exact .inr ⟨y,step.mpr ⟨x,⟨_,seen h hx,rfl⟩,hf.allFree xy⟩,hg.allFree v⟩

/-- Any nonempty result at a regrouped middle is still inside the
specified upper bound. The stronger conclusion also rules out faults
even when the remaining rows have no normal exit. -/
theorem Triple.upper_reindex (t : Triple P (f ;; g) (Upper Q))
    (hf : Prog f) (hg : Prog g) (p : Upper (Reach P f) s) (u : Sees Y s) :
    ¬ observe (extend g Y) none ∧
    ((∃ y, observe (extend g Y) (some y)) → Sat (observe (extend g Y)) (Upper Q)) := by
  obtain ⟨m,d,X,⟨r,h,b⟩,a⟩ := p
  obtain ⟨w,e,l,i,q⟩ := t.run (spread_sees r) b
  have safe := fun (bad : observe (extend g Y) none) =>
    e.safe (hf.reindex_bound hg h a u d bad)
  refine ⟨safe,fun live => ⟨⟨_,live⟩,⟨safe,fun _ => Iff.rfl⟩,l,?_,q⟩⟩
  exact fun y hy => i ((e.mem y).mp (hf.reindex_bound hg h a u d hy))

/-- A single-row call can guarantee a hit exactly when it is safe
and produces a suitable witness at every policy. -/
theorem hit_at_row {x : Row Loc} :
    Triple (AtRow x) g (Lower (Upper (Atom W))) ↔
      ∀ a, ¬ g x a none ∧ ∃ y, g x a (some y) ∧ row W y := by
  constructor
  · intro t a
    obtain ⟨s,h,u⟩ := t.test a x (fun _ => Iff.rfl)
    obtain ⟨y,m,q⟩ := lower_upper_atom.mp u
    exact ⟨h.safe,y,(h.mem y).mpr m,q⟩
  · intro e
    have b : BoundedBy (AtRow x) g (fun _ _ => True) := by
      intro s h y m a z out
      have k : y = x := (h y).mp m
      subst y
      cases z with
      | none => exact False.elim ((e a).1 out)
      | some y => exact ⟨_,rfl,trivial⟩
    have f : Forces (AtRow x) g W := fun _ h => ⟨x,(h x).mpr rfl,fun a => (e a).2⟩
    exact (Triple.of_bound_hit b f).weaken (fun _ h => h.2)

/-- For a fixed hit, collect all single rows whose calls would
guarantee that hit in isolation. That row predicate already suffices
as a public certificate. Safety of the other rows is handled separately. -/
theorem Triple.hit_cut (t : Triple M g (Lower (Upper (Atom W)))) :
    ∃ φ : Value Loc → HProp Loc, (M ⊢ᶜ Lower (Upper (Atom φ))) ∧
      Triple (Upper (Atom φ)) g (Lower (Upper (Atom W))) := by
  let φ := fun v h => Triple (AtRow (v,h)) g (Lower (Upper (Atom W)))
  refine ⟨φ,?_,?_⟩
  · intro s m
    obtain ⟨x,hx,force⟩ := t.forces (fun _ p => p) m
    refine lower_upper_atom.mpr ⟨x,hx,?_⟩
    have safe (a : Allocator Loc) : ¬ g x a none := by
      obtain ⟨_,h,_⟩ := t.run (spread_sees _) m
      exact step_safe h (x := x) (a := a) ⟨_,hx,rfl⟩
    exact hit_at_row.mpr (fun a => ⟨safe a,force a⟩)
  · apply (triple_from_upper_iff ?_).mpr
    · exact fun x m a => (show Triple (AtRow x) g (Lower (Upper (Atom W))) from m).test a x
        (fun _ => Iff.rfl)
    · rintro s ⟨J,⟨j⟩,v,rfl,h⟩
      obtain ⟨y,e,w⟩ := lower_upper_atom.mp (h j)
      exact lower_upper_atom.mpr ⟨y,⟨j,e⟩,w⟩

/-- Use the actual origin of one selected row. This claim only gives
an exit. For example it does not certify that other rows are safe. -/
theorem Triple.exit_of_hit {φ : Value Loc → HProp Loc}
    (t : Triple (Upper (Atom φ)) g (Lower (Upper (Atom W))))
    (p : Lower (Upper (Atom φ)) s) (u : Sees Y s) :
    ∃ y, observe (extend g Y) (some y) ∧ row W y := by
  obtain ⟨x,m,n⟩ := lower_upper_atom.mp p
  obtain ⟨a,b⟩ := origin u m
  obtain ⟨r,h,k⟩ := t.test a x (upper_atom.mpr (by rintro _ rfl; exact n))
  obtain ⟨y,e,l⟩ := lower_upper_atom.mp k
  exact ⟨y,⟨a,step.mpr ⟨x,b,(h.mem y).mpr e⟩⟩,l⟩

/-- A public cut for any downward constraint and any nonempty family
of hits needs exactly one robust source predicate per target, in
addition to the valid composite upper bound. -/
theorem cut_hits_iff [Nonempty I] (W : I → Value Loc → HProp Loc)
    (hf : Prog f) (hg : Prog g) :
    HasCut P f g (Both (Upper Q) (AllOf fun i => Lower (Upper (Atom (W i))))) ↔
    Triple P (f ;; g) (Upper Q) ∧
      ∀ i, ∃ φ : Value Loc → HProp Loc, Triple P f (Lower (Upper (Atom φ))) ∧
        Triple (Upper (Atom φ)) g (Lower (Upper (Atom (W i)))) := by
  constructor
  · rintro ⟨M,a,b⟩
    refine ⟨(a.bind b).weaken (fun _ h => h.1),?_⟩
    intro i
    obtain ⟨φ,u,v⟩ := (b.weaken (Q' := Lower (Upper (Atom (W i))))
      (fun _ h => h.2 i)).hit_cut
    exact ⟨φ,a.weaken u,v⟩
  · rintro ⟨t,hs⟩
    refine ⟨_,t.reach,?_⟩
    rintro Y ⟨s,h,m⟩
    have hit (i : I) : ∃ y, observe (extend g Y) (some y) ∧ row (W i) y := by
      obtain ⟨φ,a,b⟩ := hs i
      exact b.exit_of_hit (reach_le a m) h
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨y,e,_⟩ := hit i
    obtain ⟨r,u,q⟩ := (t.upper_reindex hf hg ⟨s,Group.incl_refl _,m⟩ h).2 ⟨y,e⟩
    refine ⟨r,u,q,?_⟩
    intro j
    obtain ⟨z,v,b⟩ := hit j
    exact lower_upper_atom.mpr ⟨z,(u.mem _).mp v,b⟩

/-- With no named target, only collective progress can obstruct
the cut. A different contributor may witness each intermediate group. -/
theorem cut_upper_iff (hf : Prog f) (hg : Prog g) :
    HasCut P f g (Upper Q) ↔ Triple P (f ;; g) (Upper Q) ∧
      ∃ φ : Value Loc → HProp Loc, Triple P f (Lower (Upper (Atom φ))) ∧
        Triple (Upper (Atom φ)) g (fun _ => True) := by
  have hit : Lower (Upper (Atom (Loc := Loc) fun _ : Value Loc => fun _ => True)) = fun _ => True := by
    funext r; apply propext
    obtain ⟨x,m⟩ := r.live
    exact iff_true_intro (lower_upper_atom.mpr ⟨x,m,trivial⟩)
  have e : Both (Upper Q) (AllOf fun _ : Unit => (fun _ => True)) = Upper Q := by
    funext r; exact propext ⟨And.left,fun h => ⟨h,fun _ => trivial⟩⟩
  have k := cut_hits_iff (P := P) (Q := Q) (fun _ : Unit => fun _ _ => True) hf hg
  simpa only [hit,e,forall_const] using k

/-- The validity of the composite already gives the full upper
part. The only remaining issue is a public cut for plain validity. -/
theorem cut_upper_iff_progress (hf : Prog f) (hg : Prog g) :
    HasCut P f g (Upper Q) ↔ Triple P (f ;; g) (Upper Q) ∧
      HasCut P f g (fun _ => True) := by
  constructor
  · rintro ⟨M,a,b⟩
    exact ⟨a.bind b,_,a,b.weaken (fun _ _ => trivial)⟩
  · rintro ⟨t,M,a,b⟩
    refine ⟨_,t.reach,?_⟩
    rintro Y ⟨s,h,m⟩
    obtain ⟨r,u,_⟩ := b.run h (reach_le a m)
    obtain ⟨y,z⟩ := r.live
    exact (t.upper_reindex hf hg ⟨s,Group.incl_refl _,m⟩ h).2 ⟨y,(u.mem _).mpr z⟩

end
end CSL
