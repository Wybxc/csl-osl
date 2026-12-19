import CSL.Numbering
import CSL.Lifecycle
import CSL.ReceiptCases

/-! Distinguish a joint certificate for every batch from a certificate
per request. These proofs use actual generated library calls. -/
namespace CSL.Numbering
noncomputable section
open Receipt
variable {k : Comp Word}

theorem single (j : Addr) (w : Word) (n : Nat) :
    pending j (Group.one (before j w n)) :=
  ⟨n,into_fusion _ ⟨w,fun _ => Iff.rfl⟩⟩

theorem assign_batch (ok : Service k) (encode : Nat → Nat) (j : Addr) (R : HCtx Word) :
    Triple (Sep (Fusion (pending j)) R) (assign encode k j)
      (Sep (Both (posted j) (AllOf fun n =>
        Cond (fun v _ => v.number = n) (posted j))) R) := by
  obtain ⟨t,a⟩ := assign_specs ok encode j
  exact batch (assign_prog ok encode j) t a R

theorem batch_post (ok : Service k) (encode : Nat → Nat) (j : Addr) :
    Triple (Fusion (pending j)) (assign encode k j) (posted j) := by
  simpa only [posted_fusion] using (assign_specs ok encode j).1.fusion

/-- Exact observation on a nonempty two-request, two-cache input. A
collision of assigned numbers collapses the two sets of four outcomes.
There is no need to distinguish their origins in the public result. -/
theorem two_requests (ok : Service k) (encode : Nat → Nat)
    {m n : Nat} {old : Word} {X : Collect Word}
    (h : Sees X ((arrivals m old).union (arrivals n old))) :
    ∃ r, Sees (extend (assign encode k (loc 1)) X) r ∧
      ∀ z, r.has z ↔ (∃ b g, z = attach (after (loc 1) (encode m) b) (cache g)) ∨
        (∃ b g, z = attach (after (loc 1) (encode n) b) (cache g)) := by
  have one (i : Nat) :
      Triple (Atom (Function.curry (arrivals i old).has)) (assign encode k (loc 1))
        (Atom fun v f => ∃ b g, (v,f) = attach (after (loc 1) (encode i) b) (cache g)) := by
    apply Triple.bind (Q := Atom (Function.curry (arrivals (encode i) old).has))
    · apply Triple.ret
      intro s e
      rw [atom_has.mp e,atom_has]
      apply Group.ext; intro y
      constructor
      · rintro ⟨_,⟨_,f,rfl,hf,rfl⟩,rfl⟩
        exact ⟨_,f,rfl,hf,rfl⟩
      · rintro ⟨_,f,rfl,hf,rfl⟩
        exact ⟨_,⟨_,f,rfl,hf,rfl⟩,rfl⟩
    · rintro Y ⟨s,u,e⟩
      rw [atom_has.mp e] at u
      exact four_results ok u
  obtain ⟨r,hout,g⟩ := ((one m).plus (one n)).run h
    (plus_iff.mpr ⟨_,_,rfl,atom_has.mpr rfl,atom_has.mpr rfl⟩)
  obtain ⟨s,t,rfl,l,b⟩ := plus_iff.mp g
  exact ⟨_,hout,fun z => or_congr (l z) (b z)⟩

/-- Both an address-dependent service and a constant-number replacement
satisfy the batch client contract, including arbitrary backgrounds. -/
example (j : Addr) (R : HCtx Word) :
    ∀ c ∈ [assign id buffered j,assign (fun _ => 7) direct j],
      Triple (Sep (Fusion (pending j)) R) c
        (Sep (Both (posted j) (AllOf fun n =>
          Cond (fun v _ => v.number = n) (posted j))) R) := by
  intro c h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact assign_batch buffered_ok _ _ _
  · exact assign_batch direct_ok _ _ _

/-- Even one extra noncolliding request makes a larger reachable result.
No use is made of the implementation of the service. -/
theorem no_fixed_aux (ok : Service k) (j : Addr) (encode : Nat → Nat)
    {m n : Nat} (ne : encode m ≠ encode n) :
    ¬ ∃ D, Triple (Fusion (pending j)) (assign encode k j) D ∧ Tight (Both (posted j) D) := by
  intro cert
  have base := batch_post ok encode j
  have tight := base.joint_iff_reach.mp cert
  let x (i : Nat) := Group.one (before j Space.unit i)
  let u := (x m).union (x n)
  have one : Fusion (pending j) (x m) := into_fusion _ (single ..)
  have two : Fusion (pending j) u := by
    refine ⟨Bool,inferInstance,(fun b => cond b (x m) (x n)),?_,?_⟩
    · apply Group.ext; intro y; constructor
      · rintro (a|b)
        · exact ⟨true,a⟩
        · exact ⟨false,b⟩
      · rintro ⟨i,h⟩; cases i
        · exact .inr h
        · exact .inl h
    · intro b; cases b <;> exact single ..
  obtain ⟨s,hs,a⟩ := (assign_one ok encode j Space.unit m).run
    (spread_sees (x m)) (fun _ => Iff.rfl)
  obtain ⟨t,ht,b⟩ := (assign_one ok encode j Space.unit n).run
    (spread_sees (x n)) (fun _ => Iff.rfl)
  obtain ⟨r,hr,_⟩ := base.run (spread_sees u) two
  have sub : s ≤ r := exits_mono
    (sub_spread (spread_sees (x m)) (show x m ≤ u from fun _ hx => .inl hx)) hs hr
  have more : t ≤ r := exits_mono
    (sub_spread (spread_sees (x n)) (show x n ≤ u from fun _ hx => .inr hx)) ht hr
  have eq := tight ⟨_,⟨_,spread_sees _,one⟩,hs⟩ ⟨_,⟨_,spread_sees _,two⟩,hr⟩ sub
  have present : r.has (after j (encode n) true) := more ((b _).mpr (.inl rfl))
  rw [← eq] at present
  rcases (a _).mp present with e|e <;>
    exact ne (congrArg (fun y : Row Word => y.1.number) e.symm)

theorem neither_tight (j : Addr) : ¬ Tight (posted j) ∧ ¬ Tight sameNumber := by
  constructor
  · intro h
    exact no_fixed_aux direct_ok j id (m := 0) (n := 1) (by decide)
      ⟨posted j,batch_post direct_ok id j,fun _ _ a b => h a.1 b.1⟩
  · intro h
    let s := Group.one (after j 0 true)
    let u := s.union (Group.one (after j 0 false))
    have l : sameNumber s := ⟨0,upper_atom.mpr (by rintro _ rfl; rfl)⟩
    have r : sameNumber u := ⟨0,upper_atom.mpr (by rintro _ (rfl|rfl) <;> rfl)⟩
    have e := h l r (fun _ k => .inl k)
    have b : u.has (after j 0 false) := .inr rfl
    rw [← e] at b
    have bad : after j 0 false = after j 0 true := b
    exact Bool.false_ne_true (congrArg (fun y : Row Word => y.1.accepted) bad)

/-- Every nonempty result is a union of singleton groups. -/
theorem fuse_numbers (r : Cap Word) : Fusion sameNumber r := by
  apply fusion_iff_tests.mpr
  intro φ h
  obtain ⟨x,hx,t⟩ := lower_upper_atom.mp h
  refine ⟨Group.one x,by rintro _ rfl; exact hx,
    ⟨x.1.number,upper_atom.mpr ?_⟩,lower_upper_atom.mpr ⟨x,rfl,t⟩⟩
  rintro _ rfl; exact rfl

/-- Taking fusion separately loses the pairing, already for two rows. -/
theorem separate_fusions_fail (j : Addr) :
    let r := (Group.one (after j 0 true)).union (Group.one (after j 1 false))
    Both (Fusion (posted j)) (Fusion sameNumber) r ∧ ¬ Fusion (Both (posted j) sameNumber) r := by
  intro r
  have recording : posted j r := by
    refine ⟨upper_atom.mpr ?_,?_⟩
    · rintro _ (rfl|rfl) <;> exact ⟨j,rfl,rfl⟩
    · intro b; cases b
      · exact lower_upper_atom.mpr ⟨_,.inr rfl,rfl⟩
      · exact lower_upper_atom.mpr ⟨_,.inl rfl,rfl⟩
  refine ⟨⟨into_fusion _ recording,fuse_numbers r⟩,?_⟩
  unfold sameNumber
  rw [fusion_by_key Word.number,posted_fusion]
  intro all
  have only : posted j (Group.one (after j 0 true)) := by
    apply all 0
    intro x; constructor
    · rintro rfl; exact ⟨.inl rfl,rfl⟩
    · rintro ⟨(h|h),n⟩
      · exact h
      · change x = after j 1 false at h; subst x; contradiction
  obtain ⟨_,rfl,b⟩ := lower_upper_atom.mp (only.2 false)
  contradiction

/-- Copy the number returned by the service to the ledger, instead of
assigning a number independently of its transient buffer. -/
def copyNumber (k : Comp Word) (j : Addr) :=
  k ;; input fun v => record j v.number

theorem copy_prog (ok : Service k) (j : Addr) : Prog (copyNumber k j) :=
  .seq ok.program (.input fun _ => .input fun _ => .seq (.write _ _) (.read _))

theorem store (j : Addr) (old v : Word) :
    Triple (AtRow (v,Heap.cell j old)) (input fun w => record j w.number)
      (AtRow (after j v.number v.accepted)) := by
  apply Triple.dispatch
  apply (record_one j old v.number v.accepted).strengthen
  intro r p; apply upper_atom.mpr; intro y hy
  have e : y = (v,Heap.cell j old) := (p y).mp hy
  subst y; exact ⟨rfl,j,rfl,rfl⟩

theorem copy_post (ok : Service k) (j : Addr) :
    Triple (pending j) (copyNumber k j) (posted j) := by
  apply Triple.alt
  intro n; rw [← posted_fusion]
  apply Triple.fusion; apply Triple.alt; intro old
  apply (ok.framed j old n).bind
  have per (b : Bool) : Triple (Upper (Atom (reports (pt j.val old) b)))
      (input fun w => record j w.number)
      (Upper (Atom fun v h => v.accepted = b ∧ pt j.val v h)) := by
    apply Triple.rows
    rintro ⟨⟨a,m⟩,h⟩ ⟨e,g⟩
    change a = b at e
    change pt j.val old h at g
    rw [pt_loc] at g
    subst h; subst b
    exact (store j old (entry m a)).eachOut ⟨rfl,j,rfl,rfl⟩
  apply ((per true).plus (per false)).weaken
  intro _ h
  obtain ⟨s,t,rfl,a,b⟩ := plus_iff.mp h
  refine ⟨upper_atom.mpr ?_,?_⟩
  · rintro _ (l|l)
    · exact (upper_atom.mp a l).2
    · exact (upper_atom.mp b l).2
  · intro v; cases v
    · obtain ⟨x,hx⟩ := t.live
      exact lower_upper_atom.mpr ⟨_,.inr hx,(upper_atom.mp b hx).1⟩
    · obtain ⟨x,hx⟩ := s.live
      exact lower_upper_atom.mpr ⟨_,.inl hx,(upper_atom.mp a hx).1⟩

/-- The occupied ledger does not move the preferred free location 2 or 3. -/
theorem offer_ledger (old : Word) (g : Bool) (p : Addr) :
    policy.offers ((Heap.cell (loc 1) old).join (cache g)) p ↔ p = loc (code g) := by
  let h := (Heap.cell (loc 1) old).join (cache g)
  have miss : (Heap.cell (loc 1) old).get (loc 0) = none :=
    Heap.get_other Heap.emp _ (by decide)
  have key : h.get (loc 0) = (cache g).get (loc 0) := by
    change ((Heap.cell (loc 1) old).get (loc 0)).or _ = _
    rw [miss]; rfl
  have same : pick h = pick (cache g) := by unfold pick; rw [key]
  have ne : loc (code g) ≠ loc 1 := by cases g <;> decide
  have fresh : h.get (pick h) = none := by
    rw [same]; apply (Heap.join_none ..).mpr
    refine ⟨?_,cache_free g⟩
    rw [pick_cache]; exact Heap.get_other Heap.emp _ ne
  exact (prefer_free (pick := pick) fresh p).trans (by rw [same,pick_cache])

/-- The functional contract alone permits a release of the transient
number. Even a common nonempty rectangle is impossible on these caches. -/
theorem copy_no_common (Q : Ctx Word) :
    ¬ Triple (Sep (pending (loc 1)) (· = flags)) (copyNumber buffered (loc 1))
      (Lower (Sep Q (· = flags))) := by
  intro t
  let old := bit false
  have d := cell_disjoint (show loc 1 ≠ loc 0 by decide)
  have initial : Sep (pending (loc 1)) (· = flags) (arrivals 0 old) :=
    ⟨Group.one (before (loc 1) old 0),flags,
      by rintro _ _ rfl ⟨b,rfl⟩; exact d _ _,rfl,single ..,rfl⟩
  obtain ⟨r,h,q⟩ := t.run (fixed_sees policy _) initial
  refine no_rectangle ?_ Q q
  intro y hy
  obtain ⟨_,⟨_,_,rfl,⟨g,rfl⟩,rfl⟩,run⟩ := (fixed_exit h y).mp hy
  obtain ⟨x,a,b⟩ := seq_normal.mp run
  have one (u : Bool) (e : issue u (attach (before (loc 1) old 0) (cache g))
      policy (some x)) :
      x = attach (entry (code g) u,Heap.cell (loc 1) old) (cache g) := by
    unfold issue at e
    obtain ⟨p,hp,eq⟩ := (Scratch.eval ..).mp e
    have sel := (offer_ledger old g p).mp hp
    subst p; exact Option.some.inj eq
  have issued : ∃ u, x = attach (entry (code g) u,Heap.cell (loc 1) old) (cache g) := by
    rcases (either_eval ..).mp a with e|e
    · exact ⟨true,one _ e⟩
    · exact ⟨false,one _ e⟩
  obtain ⟨u,rfl⟩ := issued
  have prog : Prog (input fun w : Word => record (loc 1) w.number) :=
    .input fun _ => .input fun _ => .seq (.write _ _) (.read _)
  have pass := (store (loc 1) old (entry (code g) u)).frame_row prog
    (f := cache g) (d _ _)
  obtain ⟨_,o,l⟩ := pass.test policy _ (fun _ => Iff.rfl)
  have ey : y = attach (after (loc 1) (code g) u) (cache g) := (l y).mp ((o.mem y).mp b)
  subst y
  have key : (Heap.cell (loc 1) (entry (code g) u)).get (loc 0) = none :=
    Heap.get_other Heap.emp _ (by decide)
  unfold tracks
  simp only [attach,after,Heap.join,key,Option.none_or,cache,Heap.get_cell]
  cases g <;> rfl

theorem copy_not_independent :
    ¬ Triple (Sep (pending (loc 1)) (· = flags)) (copyNumber buffered (loc 1))
      (Sep (posted (loc 1)) (· = flags)) :=
  no_independent_of_no_common (copy_no_common _)

theorem copy_not_shared : ¬ Triple (pending (loc 1)) (copyNumber buffered (loc 1)) sameNumber :=
  fun h => copy_not_independent (isolated (copy_prog buffered_ok _) (copy_post buffered_ok _) h _)

end
end CSL.Numbering
