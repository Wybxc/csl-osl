import CSL.CommandFootprint

/-! Contracts on owned subheaps can certify replacement even when
the containing group has no product decomposition. The equality holds
in every allocator component, before a suffix can make another query. -/
namespace CSL.Cmd
noncomputable section
variable {Loc I : Type} [InfiniteLoc Loc] {c k : Cmd Loc} {P Q : HCtx Loc}
  {F G : HProp Loc} {h : Heap Loc}

/-- Both implementations return exactly the heaps described by G
on every single local input in F. The untouched remainder need not
be the same for different inputs. G may describe multiple heaps. -/
theorem agree_local (hc : Program c) (hk : Program k)
    (left : Triple (Upper (Atom F)) c (Atom G))
    (right : Triple (Upper (Atom F)) k (Atom G))
    (own : hsep F (fun _ => True) h) (a b : Allocator Loc) : c h a = k h b := by
  obtain ⟨x,f,d,rfl,m,_⟩ := own
  have one : Upper (Atom F) (Group.one x) :=
    upper_atom.mpr (by rintro _ rfl; exact m)
  obtain ⟨s,u,p⟩ := left.test (a.down f) x one
  obtain ⟨t,v,q⟩ := right.test (b.down f) x one
  funext z
  apply propext
  rw [(hc.simulates _ _ _ d u.safe).2,(hk.simulates _ _ _ d v.safe).2]
  exact exists_congr fun g => and_congr
    (((u.mem g).trans (p g)).trans ((v.mem g).trans (q g)).symm) Iff.rfl

/-- Footprint descriptions can overlap. It is enough that each input
has at least one explanation. No disjointness across the group is needed. -/
theorem replace_local {A B : I → HProp Loc}
    (hc : Program c) (hk : Program k)
    (left : ∀ i, Triple (Upper (Atom (A i))) c (Atom (B i)))
    (right : ∀ i, Triple (Upper (Atom (A i))) k (Atom (B i)))
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ i, hsep (A i) (fun _ => True) h)))
    (suffix : Cmd Loc) : Triple P (c ;; suffix) Q ↔ Triple P (k ;; suffix) Q := by
  have same {s} (m : P s) (x) (j : s.has x) : (c ;; suffix) x = (k ;; suffix) x := by
    obtain ⟨i,u⟩ := upper_atom.mp (cover m) j
    exact congrArg (extend suffix) (funext fun a => agree_local hc hk (left i) (right i) u a a)
  exact ⟨fun t => t.congr (fun _ m x j => same m x j),
    fun t => t.congr (fun _ m x j => (same m x j).symm)⟩

/-- Here the local answers can be implicit. Each local specification
only needs to describe an antichain of possible result groups.
Different inputs can make different choices from the antichain. -/
theorem independent_local {A : I → HProp Loc} {D : I → HCtx Loc}
    (t : Triple P c Q) (hc : Program c)
    (localSpec : ∀ i, Triple (Upper (Atom (A i))) c (D i)) (tight : ∀ i, Tight (D i))
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ i, hsep (A i) (fun _ => True) h)))
    (R : HCtx Loc) : Triple (Sep P R) c (Sep Q R) := by
  apply independent_on t hc _ R
  intro s m h j a b
  obtain ⟨i,x,f,d,rfl,v,_⟩ := upper_atom.mp (cover m) j
  have one : Upper (Atom (A i)) (Group.one x) :=
    upper_atom.mpr (by rintro _ rfl; exact v)
  obtain ⟨u,out,q⟩ := (localSpec i).run (spread_sees _) one
  have full (l) : Represents (c x l) u := by
    obtain ⟨w,run,k⟩ := (localSpec i).test l x one
    have sub : w ≤ u := fun {g} z =>
      (exit_iff out g).mpr ⟨l,x,⟨x,rfl,rfl⟩,(run.mem g).mpr z⟩
    exact tight i k q sub ▸ run
  have left := full (a.down f)
  have right := full (b.down f)
  funext z
  apply propext
  rw [(hc.simulates _ _ _ d left.safe).2,(hc.simulates _ _ _ d right.safe).2]
  exact exists_congr fun g =>
    and_congr ((left.mem g).trans (right.mem g).symm) Iff.rfl


/-- Each case has a definite local outcome set and may carry a
different group of private records. An additional independent frame
is common to the whole collection, not chosen separately per case. -/
theorem batch_frame [Nonempty I] {A B : I → HProp Loc}
    (prog : Program c) (localSpec : ∀ i, Triple (Upper (Atom (A i))) c (Atom (B i)))
    (records : I → HCtx Loc) (R : HCtx Loc) :
    Triple (Sep (SumOf fun i => Sep (Atom (A i)) (records i)) R) c
      (Sep (SumOf fun i => Sep (Atom (B i)) (records i)) R) := by
  apply independent_local (A := A) (D := fun i => Atom (B i)) _
    prog localSpec (fun _ => tight_atom _) _ R
  · apply Triple.sumOf
    intro i
    exact independent ((localSpec i).strengthen (fun u m => ⟨u,Group.incl_refl u,m⟩))
      prog (tight_atom _) _
  · rintro _ ⟨groups,rfl,entries⟩
    apply upper_atom.mpr
    rintro h ⟨i,m⟩
    obtain ⟨_,_,state,_,_,split⟩ := entries i
    obtain ⟨x,f,d,rfl,own,_⟩ := (split h).mp m
    exact ⟨i,x,f,d,rfl,(state x).mp own,trivial⟩

end
end CSL.Cmd
