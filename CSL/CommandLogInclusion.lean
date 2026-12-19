import CSL.CommandAuditWait

/-! A product plus a possibly overlapping group of denials is
one-way coverage. A product alone gives coverage in both directions.
On the two-cell interface, ordinary points-to tests suffice. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {d q : Loc} {w : Value Loc}
  {s l f : Group (Heap Loc)} {A B : HCtx Loc} {h : Heap Loc} {v : Bool}

/-- All copies may be admitted even if the local group is correlated
or carries many cells. -/
theorem mark_copy
    (m : Sep (Plus (Atom (pt (.loc d) (.bool true))) (Atom (pt (.loc d) (.bool false)))) A s)
    (i : s.has h) (b : Bool) : s.has (h.put d (some (.bool b))) := by
  obtain ⟨bits,g,all,_,cut,parts⟩ := m
  obtain ⟨j,k,sep,rfl,y,n⟩ := (parts h).mp i
  obtain ⟨v,rfl⟩ := ((flags d _).mp all j).mp y
  rw [Heap.put_join ((beside_cell ..).mp sep.symm)]
  have z : bits.has (Heap.cell d (.bool b)) := ((flags d _).mp all _).mpr ⟨b,rfl⟩
  exact (parts _).mpr ⟨_,_,cut _ z _ n,by simp [Heap.cell],z,n⟩

private theorem change_mark {F : HProp Loc}
    (p : hsep F (pt (.loc d) (.bool v)) h) (b : Bool) :
    hsep F (pt (.loc d) (.bool b)) (h.put d (some (.bool b))) := by
  rw [hsep_comm,cell_split] at p
  obtain ⟨g,cut,m,rfl⟩ := p
  rw [hsep_comm,Heap.put_put]
  exact cell_intro cut m

/-- Construct the entire product using the original mark program,
retaining the actual residual witness shared by its two branches. -/
private theorem complete_column (p : Resource (pt (.loc d) (.bool true)) A l) :
    let marks := Plus (Atom (pt (.loc d) (.bool true))) (Atom (pt (.loc d) (.bool false)))
    ∃ u, Sep marks A u ∧ ∀ g, u.has g ↔ l.has g ∨
      ∃ h, l.has h ∧ g = h.put d (some (.bool false)) := by
  intro marks
  obtain ⟨u,out,post⟩ := (veto_mark d A).run (spread_sees l) p
  refine ⟨u,post,?_⟩
  intro g
  have eq a h (i : l.has h) :
      [cmd| choose(skip, *#(Value.loc d) := #false)] h a (some g) ↔
        g = h ∨ g = h.put d (some (.bool false)) := by
    rw [either_eval]
    apply or_congr
    · exact ⟨Option.some.inj,congrArg some⟩
    · simp [store,slot_val d (decision_read p i),val]
  rw [exit_iff out]
  constructor
  · rintro ⟨a,h,j,z⟩
    have i := seen (spread_sees l) j
    rcases (eq a h i).mp z with rfl|e
    · exact .inl i
    · exact .inr ⟨h,i,e⟩
  · rintro (i|⟨h,i,rfl⟩)
    · exact ⟨.allFree,g,⟨g,i,rfl⟩,(eq _ g i).mpr (.inl rfl)⟩
    · exact ⟨.allFree,h,⟨h,i,rfl⟩,(eq _ h i).mpr (.inr rfl)⟩

private theorem hit_copy
    (take : A ⊢ᶜ Upper (Atom (fun h => ∃ w, pt (.loc q) w h)))
    (p : Resource (pt (.loc d) (.bool v)) A l)
    (transfer : ∀ w,
      Lower (Upper (Atom (hsep (pt (.loc q) w) (pt (.loc d) (.bool v))))) s →
        Lower (Upper (Atom (hsep (pt (.loc q) w) (pt (.loc d) (.bool (!v)))))) s)
    (sub : l ≤ s) (i : l.has h) : s.has (h.put d (some (.bool (!v)))) := by
  obtain ⟨g,m,part,_⟩ := p
  obtain ⟨a,b,sep,rfl,j,w⟩ := part h i
  obtain ⟨z,y⟩ := upper_atom.mp (take m) j
  have original : hsep (pt (.loc q) z) (pt (.loc d) (.bool v)) (a.join b) :=
    ⟨_,_,sep,rfl,y,w⟩
  obtain ⟨k,n,t⟩ := lower_upper_atom.mp
    (transfer z (lower_upper_atom.mpr ⟨_,sub i,original⟩))
  exact cell_unique _ _ (pt_unique _ _) t (change_mark original (!v)) ▸ n

/-- An inclusion between *whole-group* hits. Conditioning on
approvals first would discard every candidate denial. -/
theorem coverage_iff
    (take : A ⊢ᶜ Upper (Atom (fun h => ∃ w, pt (.loc q) w h)))
    (base : Plus (Resource (pt (.loc d) (.bool true)) A)
      (Resource (pt (.loc d) (.bool false)) B) s) :
    let z := Value.loc d
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    let test := fun b w => Lower (Upper (Atom (hsep (pt (.loc q) w) (pt z (.bool b))))) s
    Plus (Sep marks A) (Resource (pt z (.bool false)) B) s ↔
      ∀ w, test true w → test false w := by
  intro z marks test
  constructor
  · intro prod w y
    obtain ⟨h,i,m⟩ := lower_upper_atom.mp y
    obtain ⟨u,f,rfl,p,n⟩ := plus_iff.mp prod
    rcases i with j|j
    · exact lower_upper_atom.mpr ⟨_,.inl (mark_copy p j false),change_mark m false⟩
    · rw [hsep_comm] at m
      have e : h.get d = some (.bool true) := load_cell m
      cases Option.some.inj ((decision_read n j).symm.trans e)
  · intro yes
    obtain ⟨l,f,rfl,p,n⟩ := plus_iff.mp base
    obtain ⟨u,m,all⟩ := complete_column p
    refine plus_iff.mpr ⟨u,f,Group.ext ?_,m,n⟩
    intro g
    constructor
    · rintro (i|i)
      · exact .inl ((all g).mpr (.inl i))
      · exact .inr i
    · rintro (i|i)
      · rcases (all g).mp i with j|⟨h,j,rfl⟩
        · exact .inl j
        · exact hit_copy take p yes (fun _ => Or.inl) j
      · exact .inr i

theorem coverage_both_iff
    (take : A ⊢ᶜ Upper (Atom (fun h => ∃ w, pt (.loc q) w h)))
    (other : B ⊢ᶜ Upper (Atom (fun h => ∃ w, pt (.loc q) w h)))
    (base : Plus (Resource (pt (.loc d) (.bool true)) A)
      (Resource (pt (.loc d) (.bool false)) B) s) :
    let z := Value.loc d
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    let test := fun b w => Lower (Upper (Atom (hsep (pt (.loc q) w) (pt z (.bool b))))) s
    Sep marks A s ↔ ∀ w, test true w ↔ test false w := by
  intro z marks test
  constructor
  · intro prod w
    have both (b : Bool) (m : test b w) : test (!b) w := by
      obtain ⟨h,i,p⟩ := lower_upper_atom.mp m
      exact lower_upper_atom.mpr ⟨_,mark_copy prod i (!b),change_mark p (!b)⟩
    exact ⟨both true,both false⟩
  · intro yes
    obtain ⟨l,f,rfl,p,n⟩ := plus_iff.mp base
    obtain ⟨u,m,all⟩ := complete_column p
    have same : l.union f = u := by
      apply Group.ext
      intro g
      rw [all]
      constructor
      · rintro (i|i)
        · exact .inl i
        · have j : (l.union f).has (g.put d (some (.bool true))) :=
            hit_copy other n (fun w => (yes w).mpr) (fun _ => Or.inr) i
          rcases j with hit|bad
          · exact .inr ⟨_,hit,by rw [Heap.put_put,Heap.put_same (decision_read n i)]⟩
          · have e := decision_read n bad
            simp at e
      · rintro (i|⟨h,i,rfl⟩)
        · exact .inl i
        · exact hit_copy take p (fun w => (yes w).mp) (fun _ => Or.inl) i
    rwa [same]

private theorem good_entry (qd : q ≠ d) (v : Bool) (w : Value Loc)
    (m : w = .unit ∨ w = .bool true) :
    Resource (pt (.loc d) (.bool v)) (retryOutcomes (.loc q))
      (Group.one ((Heap.cell q w).put d (some (.bool v)))) := by
  have give : Resource (pt (.loc d) (.bool v)) (Upper (Atom (pt (.loc q) w)))
      (Group.one ((Heap.cell q w).put d (some (.bool v)))) := by
    rw [resource_upper_atom,hsep_comm]
    apply upper_atom.mpr
    rintro _ rfl
    exact cell_intro (Heap.get_other _ _ qd.symm) (by simp)
  apply resource_mono _ give
  intro s i
  left
  apply upper_atom.mpr
  intro h j
  rcases m with rfl|rfl
  · exact .inl (upper_atom.mp i j)
  · exact .inr (upper_atom.mp i j)

/-- The two unrelated requests may return disjoint retry states:
no attempt on approvals, success on denials. This refutes even
the weakest common subproduct. -/
theorem direct_no_pair {r : Loc} (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (k : Int) (old : Value Loc) (A : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    ¬ Triple (Resource (pt z old) (reviews x y k)) (auditedLog x y z (review x))
      (Lower (Sep marks A)) := by
  intro x y z marks test
  have yes := good_entry qd true .unit (.inl rfl)
  have no := good_entry qd false (.bool true) (.inr rfl)
  obtain ⟨u,sub,full⟩ := (direct_public_iff qr qd rd k old _).mp test
    (plus_iff.mpr ⟨_,_,rfl,yes,no⟩)
  obtain ⟨g,i⟩ := u.live
  have tags (b : Bool) : g.get q = some (if b then .unit else .bool true) := by
    rcases sub (mark_copy full i b) with hit|hit
    · have e := congrArg (fun h : Heap Loc => h.get d) hit
      have f := congrArg (fun h : Heap Loc => h.get q) hit
      simp at e
      simpa [e,Heap.get_other _ _ qd] using f
    · have e := congrArg (fun h : Heap Loc => h.get d) hit
      have f := congrArg (fun h : Heap Loc => h.get q) hit
      simp at e
      simpa [e,Heap.get_other _ _ qd] using f
  cases Option.some.inj ((tags true).symm.trans (tags false))

/-- The product supplied by the veto can coexist with an extra
success on denials. The true column contains no such success. -/
theorem reviewed_not_product {r : Loc} (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (k : Int) (old : Value Loc) (A : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let marks := Plus (Atom (pt z (.bool true))) (Atom (pt z (.bool false)))
    ¬ Triple (Resource (pt z old) (reviews x y k))
      (auditedLog x y z (review x ;; veto x y)) (Sep marks A) := by
  intro x y z marks test
  have yes := good_entry qd true .unit (.inl rfl)
  have no := good_entry qd false (.bool true) (.inr rfl)
  obtain ⟨u,m,all⟩ := complete_column yes
  have whole := (veto_public_iff qr qd rd
    (veto_source.program (fun j => if j = 0 then q else r)) (veto_contract q r) k old _).mp test
    (plus_iff.mpr ⟨_,_,rfl,m,no⟩)
  let g := (Heap.cell q (.bool true)).put d (some (.bool false))
  have extra := mark_copy whole (h := g) (.inr rfl) true
  rcases extra with hit|hit
  · rcases (all _).mp hit with e|⟨h,rfl,e⟩ <;>
      have bad := congrArg (fun h : Heap Loc => h.get q) e <;>
      simp [g,Heap.get_other _ _ qd] at bad
  · have bad := congrArg (fun h : Heap Loc => h.get d) hit
    simp at bad

end
end CSL.Cmd.Settlement
