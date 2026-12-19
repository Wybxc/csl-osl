import CSL.Numbering
import CSL.Lifecycle
import CSL.ReceiptCases

/-! Distinguish a joint certificate for every batch from a certificate
per request. These proofs use actual generated library calls. -/
namespace CSL.Numbering
noncomputable section
open Receipt
variable {Loc : Type} [InfiniteLoc Loc] {k : Comp Loc}

theorem single (j : Loc) (w : Value Loc) (n : Nat) :
    pending j (Group.one (before j w n)) :=
  ⟨n,into_fusion _ ⟨w,fun _ => Iff.rfl⟩⟩

theorem assign_batch (ok : Service k) (encode : Nat → Nat) (j : Loc) (R : HCtx Loc) :
    Triple (Sep (Fusion (pending j)) R) (assign encode k j)
      (Sep (Both (posted j) (AllOf fun n =>
        Cond (fun v _ => numbered v n) (posted j))) R) := by
  obtain ⟨t,a⟩ := assign_specs ok encode j
  exact batch (assign_prog ok encode j) t a R

theorem batch_post (ok : Service k) (encode : Nat → Nat) (j : Loc) :
    Triple (Fusion (pending j)) (assign encode k j) (posted j) := by
  simpa only [posted_fusion] using (assign_specs ok encode j).1.fusion

/-- Exact observation on a nonempty two-request, two-cache input. A
collision of assigned numbers collapses the two sets of four outcomes.
There is no need to distinguish their origins in the public result. -/
theorem two_requests {j p : Loc} (d : j ≠ p) (ok : Service k) (encode : Nat → Nat)
    {m n : Nat} {old : Value Loc} {X : Collect Loc}
    (h : Sees X ((arrivals j p m old).union (arrivals j p n old))) :
    ∃ r, Sees (extend (assign encode k j) X) r ∧
      ∀ z, r.has z ↔ (∃ b g, z = attach (after j (encode m) b) (cache p g)) ∨
        (∃ b g, z = attach (after j (encode n) b) (cache p g)) := by
  have one (i : Nat) :
      Triple (Atom (Function.curry (arrivals j p i old).has)) (assign encode k j)
        (Atom fun v f => ∃ b g, (v,f) = attach (after j (encode i) b) (cache p g)) := by
    apply Triple.bind (Q := Atom (Function.curry (arrivals j p (encode i) old).has))
    · apply Triple.image (fun x => (request (encode i),x.2))
      · intro r e x b a z
        rw [atom_has.mp e] at b
        obtain ⟨_,f,rfl,hf,rfl⟩ := b
        change renumber encode (request i,(Heap.cell j old).join f) a z ↔ _
        rw [on_request]; rfl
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
      exact four_results ok d u
  obtain ⟨r,hout,g⟩ := ((one m).plus (one n)).run h
    (plus_iff.mpr ⟨_,_,rfl,atom_has.mpr rfl,atom_has.mpr rfl⟩)
  obtain ⟨s,t,rfl,l,b⟩ := plus_iff.mp g
  exact ⟨_,hout,fun z => or_congr (l z) (b z)⟩

/-- Both a buffered service and a constant-number replacement
satisfy the batch client contract, including arbitrary backgrounds. -/
example (j : Loc) (R : HCtx Loc) :
    ∀ c ∈ [assign id buffered j,assign (fun _ => 7) direct j],
      Triple (Sep (Fusion (pending j)) R) c
        (Sep (Both (posted j) (AllOf fun n =>
          Cond (fun v _ => numbered v n) (posted j))) R) := by
  intro c h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact assign_batch buffered_ok _ _ _
  · exact assign_batch direct_ok _ _ _

/-- Even one extra noncolliding request makes a larger reachable result.
No use is made of the implementation of the service. -/
theorem no_fixed_aux (ok : Service k) (j : Loc) (encode : Nat → Nat)
    {m n : Nat} (ne : encode m ≠ encode n) :
    ¬ ∃ D, Triple (Fusion (pending j)) (assign encode k j) D ∧ Tight (Both (posted j) D) := by
  intro cert
  have base := batch_post ok encode j
  have tight := base.joint_iff_reach.mp cert
  let x (i : Nat) := Group.one (before j Value.unit i)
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
  obtain ⟨s,hs,a⟩ := (assign_one ok encode j Value.unit m).run
    (spread_sees (x m)) (fun _ => Iff.rfl)
  obtain ⟨t,ht,b⟩ := (assign_one ok encode j Value.unit n).run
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
    exact ne (unique_number _ _ _ ⟨_,rfl⟩ ⟨_,congrArg Prod.fst e.symm⟩)

theorem neither_tight (j : Loc) : ¬ Tight (posted j) ∧ ¬ Tight (sameNumber (Loc := Loc)) := by
  constructor
  · intro h
    exact no_fixed_aux direct_ok j id (m := 0) (n := 1) (by decide)
      ⟨posted j,batch_post direct_ok id j,fun _ _ a b => h a.1 b.1⟩
  · intro h
    let s := Group.one (after j 0 true)
    let u := s.union (Group.one (after j 0 false))
    have l : sameNumber s := ⟨0,upper_atom.mpr (by rintro _ rfl; exact ⟨_,rfl⟩)⟩
    have r : sameNumber u := ⟨0,upper_atom.mpr (by rintro _ (rfl|rfl) <;> exact ⟨_,rfl⟩)⟩
    have e := h l r (fun _ k => .inl k)
    have b : u.has (after j 0 false) := .inr rfl
    rw [← e] at b
    have bad : after j 0 false = after j 0 true := b
    simp [after,entry] at bad

/-- Only groups fully covered by receipt keys can be decomposed this way. -/
theorem fuse_numbers (r : Cap Loc) :
    Fusion sameNumber r ↔ Upper (Atom (fun v _ => ∃ n, numbered v n)) r := by
  constructor
  · rintro ⟨J,inst,s,rfl,h⟩; apply upper_atom.mpr
    rintro _ ⟨i,b⟩; obtain ⟨n,u⟩ := h i
    exact ⟨n,upper_atom.mp u b⟩
  · intro u; apply fusion_iff_tests.mpr
    intro φ h
    obtain ⟨x,hx,t⟩ := lower_upper_atom.mp h
    obtain ⟨n,hk⟩ := upper_atom.mp u hx
    refine ⟨Group.one x,by rintro _ rfl; exact hx,
      ⟨n,upper_atom.mpr ?_⟩,lower_upper_atom.mpr ⟨x,rfl,t⟩⟩
    rintro _ rfl; exact hk

/-- All numbered slices pass vacuously on a pointer-only result. -/
theorem unnumbered (j : Loc) :
    let r := Group.one (Value.loc j,Heap.emp)
    AllOf (fun n => Cond (fun v _ => numbered v n) (posted j)) r ∧
      ¬ Fusion (Both (posted j) sameNumber) r := by
  intro r
  constructor
  · intro n s m
    obtain ⟨x,hx⟩ := s.live
    obtain ⟨e,b,h⟩ := (m x).mp hx
    change x = (.loc j,Heap.emp) at e; subst x
    cases h
  · intro h
    obtain ⟨J,inst,s,eq,g⟩ := h
    have e : r.has (.loc j,Heap.emp) := rfl
    rw [eq] at e
    obtain ⟨i,hi⟩ := e
    obtain ⟨n,t⟩ := (g i).2
    obtain ⟨_,k⟩ := upper_atom.mp t hi
    cases k

/-- Taking fusion separately loses the pairing, already for two rows. -/
theorem separate_fusions_fail (j : Loc) :
    let r := (Group.one (after j 0 true)).union (Group.one (after j 1 false))
    Both (Fusion (posted j)) (Fusion sameNumber) r ∧ ¬ Fusion (Both (posted j) sameNumber) r := by
  intro r
  have recording : posted j r := by
    refine ⟨upper_atom.mpr ?_,?_⟩
    · rintro _ (rfl|rfl) <;> exact ⟨⟨_,_,rfl⟩,j,rfl,rfl⟩
    · intro b; cases b
      · exact lower_upper_atom.mpr ⟨_,.inr rfl,1,rfl⟩
      · exact lower_upper_atom.mpr ⟨_,.inl rfl,0,rfl⟩
  have u : Fusion sameNumber r := (fuse_numbers _).mpr (upper_atom.mpr
    (fun _ b => (upper_atom.mp recording.1 b).1))
  refine ⟨⟨into_fusion _ recording,u⟩,?_⟩
  unfold sameNumber
  rw [fusion_by_partial_key numbered unique_number,posted_fusion]
  intro all
  have only : posted j (Group.one (after j 0 true)) := by
    apply all.2 0
    intro x; constructor
    · rintro rfl; exact ⟨.inl rfl,true,rfl⟩
    · rintro ⟨(h|h),n⟩
      · exact h
      · change x = after j 1 false at h; subst x
        have e := unique_number _ 1 0 ⟨false,rfl⟩ n
        contradiction
  obtain ⟨_,rfl,n,b⟩ := lower_upper_atom.mp (only.2 false)
  simp [after,entry] at b

/-- A different client copies the entire well-formed reply. It never
interprets an address as the number of a receipt. -/
def copyNumber (k : Comp Loc) (j : Loc) : Comp Loc :=
  k ;; input fun v => write (.loc j) v ;; read (.loc j)

theorem copy_prog (ok : Service k) (j : Loc) : Prog (copyNumber k j) :=
  .seq ok.program (.input fun _ => .seq (.write _ _) (.read _))

theorem store (j : Loc) (old v : Value Loc) :
    Triple (AtRow (v,Heap.cell j old)) (input fun w => write (.loc j) w ;; read (.loc j))
      (AtRow (v,Heap.cell j v)) := by
  apply Triple.dispatch
  have t := (Triple.write (.loc j) old v v).bind (Triple.read (.loc j) v _)
  rw [atom_cell,atom_cell] at t
  exact t

theorem copy_post (ok : Service k) (j : Loc) :
    Triple (pending j) (copyNumber k j) (posted j) := by
  apply Triple.alt
  intro n; rw [← posted_fusion]
  apply Triple.fusion; apply Triple.alt; intro old
  apply (ok.framed j old n).bind
  have per (b : Bool) : Triple (Upper (Atom (reports (pt (.loc j) old) b)))
      (input fun w => write (.loc j) w ;; read (.loc j))
      (Upper (Atom fun v h => (∃ m, v = entry m b) ∧ pt (.loc j) v h)) := by
    apply Triple.rows
    rintro ⟨v,h⟩ ⟨e,g⟩
    change pt (.loc j) old h at g
    rw [pt_loc] at g
    subst h
    exact (store j old v).eachOut ⟨e,j,rfl,rfl⟩
  apply ((per true).plus (per false)).weaken
  intro _ h
  obtain ⟨s,t,rfl,a,b⟩ := plus_iff.mp h
  refine ⟨upper_atom.mpr ?_,?_⟩
  · rintro _ (l|l)
    · obtain ⟨⟨m,e⟩,g⟩ := upper_atom.mp a l; exact ⟨⟨m,true,e⟩,g⟩
    · obtain ⟨⟨m,e⟩,g⟩ := upper_atom.mp b l; exact ⟨⟨m,false,e⟩,g⟩
  · intro v; cases v
    · obtain ⟨x,hx⟩ := t.live
      exact lower_upper_atom.mpr ⟨_,.inr hx,(upper_atom.mp b hx).1⟩
    · obtain ⟨x,hx⟩ := s.live
      exact lower_upper_atom.mpr ⟨_,.inl hx,(upper_atom.mp a hx).1⟩

/-- The buffered service can now expose every natural receipt number
under every policy. The complete group is independent of any frame. -/
theorem copy_independent (j : Loc) (R : HCtx Loc) :
    Triple (Sep (pending j) R) (copyNumber buffered j) (Sep (posted j) R) :=
  (copy_post buffered_ok j).independent_of_blind (copy_prog buffered_ok j)
    (buffered_blind.seq (.input (fun _ => (Blind.write _ _).seq (.read _)))) R

/-- Independence does not force a shared number. Both 0 and 1 are
reachable on a single request, even at a single policy. -/
theorem copy_not_shared (j : Loc) :
    ¬ Triple (pending j) (copyNumber buffered j) sameNumber := by
  let x := before j .unit 0
  intro t
  obtain ⟨r,h,n,u⟩ := t.test .allFree x (single ..)
  have out (i : Nat) : r.has (after j i true) := by
    apply (h.mem _).mp
    have hit : buffered x .allFree (some (entry i true,x.2)) := by
      rw [buffered,HeapLang.choose_run,either_eval]
      left
      refine ⟨i,?_⟩
      change (issue i true).run x .allFree (some (entry i true,x.2))
      rw [issue_run,Scratch.hidden_eval .unit _ (fun u => u)]
    apply seq_normal.mpr
    refine ⟨_,hit,?_⟩
    obtain ⟨s,hs,q⟩ := (store j .unit (entry i true)).test .allFree
      (entry i true,x.2) (fun _ => Iff.rfl)
    exact (hs.mem _).mpr ((q _).mpr rfl)
  have e (i : Nat) : i = n := unique_number _ _ _ ⟨true,rfl⟩ (upper_atom.mp u (out i))
  have eq := (e 0).trans (e 1).symm
  contradiction

end
end CSL.Numbering
