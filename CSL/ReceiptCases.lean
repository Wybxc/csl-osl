import CSL.Receipt
import CSL.Scratch
import CSL.Witness

/-! Instantiations live downstream of the client theorem. A counterexample uses
one fixed total allocator for both backgrounds and both decisions. -/
namespace CSL.Receipt
noncomputable section

def direct : Comp Word := either (constVal (entry 0 true)) (constVal (entry 0 false))

def issue (b : Bool) : Comp Word :=
  Scratch.run Space.unit (entry 0 b) (fun p w => entry p.number w.accepted)

def buffered : Comp Word := either (issue true) (issue false)
def mixed : Comp Word := either direct buffered

theorem direct_ok : Service direct where
  program := .either (.constVal _) (.constVal _)
  offer n := by
    apply Triple.either
    · exact (Triple.const _ _).eachOut ⟨rfl,rfl⟩
    · exact (Triple.const _ _).eachOut ⟨rfl,rfl⟩

theorem buffered_ok : Service buffered where
  program := .either (Scratch.program ..) (Scratch.program ..)
  offer n := by
    apply Triple.either
    · exact Scratch.contract _ _ _ _ (fun _ => ⟨rfl,rfl⟩)
    · exact Scratch.contract _ _ _ _ (fun _ => ⟨rfl,rfl⟩)

/-- A named pair of actual responses shared by all groups of the mixed service. -/
def core : Cap Word :=
  (Group.one (entry 0 true,Heap.emp)).union (Group.one (entry 0 false,Heap.emp))

theorem core_ok : replies emp core := by
  refine plus_iff.mpr ⟨Group.one _,Group.one _,rfl,?_,?_⟩ <;>
    apply upper_atom.mpr <;> rintro _ rfl <;> exact ⟨rfl,rfl⟩

theorem direct_exact (n : Nat) :
    Triple (AtRow (request n,Heap.emp)) direct (Atom (Function.curry core.has)) := by
  refine ((Triple.const _ _).either (Triple.const _ _)).weaken ?_
  intro _ h
  obtain ⟨s,t,rfl,p,q⟩ := plus_iff.mp h
  rw [(atRow_iff ..).mp p,(atRow_iff ..).mp q]; exact atom_has.mpr rfl

theorem replies_iff (F : HProp Word) (r : Cap Word) :
    replies F r ↔ Upper (Atom (fun _ => F)) r ∧ ∀ b, Lower (Upper (Atom (reports F b))) r := by
  unfold replies
  simp only [plus_iff,upper_atom,lower_upper_atom]
  constructor
  · rintro ⟨s,t,rfl,p,q⟩
    constructor
    · rintro _ (e|e)
      · exact (p e).2
      · exact (q e).2
    · intro b; cases b
      · obtain ⟨x,hx⟩ := t.live; exact ⟨x,.inr hx,q hx⟩
      · obtain ⟨x,hx⟩ := s.live; exact ⟨x,.inl hx,p hx⟩
  · rintro ⟨e,m⟩
    let part (b : Bool) : Cap Word := ⟨fun y => r.has y ∧ row (reports F b) y,m b⟩
    refine ⟨part true,part false,?_,fun _ hy => hy.2,fun _ hy => hy.2⟩
    apply Group.ext; intro y
    constructor
    · intro hy
      cases b : y.1.accepted
      · exact .inr ⟨hy,b,e hy⟩
      · exact .inl ⟨hy,b,e hy⟩
    · rintro (a|a) <;> exact a.1

theorem mixed_contract (n : Nat) :
    Triple (AtRow (request n,Heap.emp)) mixed
      (Both (replies emp) (Lower (Atom (Function.curry core.has)))) := by
  apply ((direct_exact n).either (buffered_ok.offer n)).weaken
  intro _ h
  obtain ⟨s,t,rfl,e,q⟩ := plus_iff.mp h
  have eq := atom_has.mp e; subst s
  refine ⟨(replies_iff ..).mpr ⟨upper_atom.mpr ?_,?_⟩,core,fun _ a => .inl a,atom_has.mpr rfl⟩
  · rintro y (a|a)
    · exact upper_atom.mp ((replies_iff ..).mp core_ok).1 a
    · exact upper_atom.mp ((replies_iff ..).mp q).1 a
  · intro b
    obtain ⟨x,hx,m⟩ := lower_upper_atom.mp (((replies_iff ..).mp core_ok).2 b)
    exact lower_upper_atom.mpr ⟨x,.inl hx,m⟩

theorem mixed_ok : Service mixed :=
  ⟨.either direct_ok.program buffered_ok.program,
    fun n => (mixed_contract n).weaken (fun _ h => h.1)⟩

theorem mixed_common (n : Nat) (R : HCtx Word) :
    Triple (Sep (AtRow (request n,Heap.emp)) R) mixed (Lower (Sep (replies emp) R)) :=
  (mixed_contract n).common mixed_ok.program
    (fun _ _ => ⟨core,core_ok,by
      intro _ h _
      obtain ⟨s,d,e⟩ := h.2
      exact (atom_has.mp e) ▸ d⟩) R

/-- Address zero is occupied in both backgrounds. Its *contents* select
which other free address will be preferred. -/
def cache (b : Bool) : Heap Word := Heap.cell (loc 0) (entry 0 b)
def flags : Group (Heap Word) := ⟨fun f => ∃ b, f = cache b,_,false,rfl⟩
def code (b : Bool) : Nat := if b then 3 else 2
def pick (h : Heap Word) : Addr :=
  loc (code (h.get (loc 0) == some (entry 0 true)))
def policy := prefer pick

theorem pick_cache (b : Bool) : pick (cache b) = loc (code b) := by
  unfold pick cache
  rw [Heap.get_cell]
  cases b <;> rfl

theorem cache_free (b : Bool) : (cache b).get (pick (cache b)) = none := by
  rw [pick_cache]
  have d : loc (code b) ≠ loc 0 := by
    intro e
    have u := congrArg (fun p : Addr => p.val.number) e
    change code b = 0 at u
    cases b <;> contradiction
  exact Heap.get_other Heap.emp _ d

theorem offers_cache (b : Bool) (p : Addr) :
    policy.offers (cache b) p ↔ p = loc (code b) := by
  rw [policy,prefer_free (cache_free b),pick_cache]

theorem issue_eval (b g : Bool) (v : Word) (z) :
    issue b (v,cache g) policy z ↔ z = some (entry (code g) b,cache g) := by
  rw [issue,Scratch.eval]; simp [offers_cache,loc,entry]

theorem either_eval (c k : Comp Word) (x : Row Word) (a : Allocator Word) (z) :
    either c k x a z ↔ c x a z ∨ k x a z := by
  constructor
  · rintro ⟨b,h⟩; cases b
    · exact .inr h
    · exact .inl h
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

theorem buffered_eval (g : Bool) (v : Word) (z) :
    buffered (v,cache g) policy z ↔
      ∃ b, z = some (entry (code g) b,cache g) := by
  rw [buffered,either_eval,issue_eval,issue_eval]
  constructor
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  · rintro ⟨b,h⟩; cases b
    · exact .inr h
    · exact .inl h

def start (n : Nat) := tensor (Group.one (request n,Heap.emp)) flags

theorem starts (n : Nat) : Sep (AtRow (request n,Heap.emp)) (· = flags) (start n) :=
  ⟨Group.one _,flags,by rintro _ _ rfl _; exact Heap.emp_disj _,rfl,fun _ => Iff.rfl,rfl⟩

theorem outcomes {k : Comp Word} {r : Cap Word} {n : Nat}
    (h : Sees (extend k (fixed policy (start n))) r) (y : Row Word) :
    r.has y ↔ ∃ g, k (request n,cache g) policy (some y) := by
  rw [fixed_exit h]; constructor
  · rintro ⟨_,⟨_,_,rfl,⟨g,rfl⟩,rfl⟩,b⟩
    exact ⟨g,by simpa [attach] using b⟩
  · rintro ⟨g,b⟩
    exact ⟨_,⟨_,_,rfl,⟨g,rfl⟩,rfl⟩,by simpa [attach] using b⟩

def tracks (y : Row Word) :=
  y.1.number = code (y.2.get (loc 0) == some (entry 0 true))

theorem tracks_attached {x : Row Word} {b : Bool} (d : x.2.disj (cache b))
    (h : tracks (attach x (cache b))) : x.1.number = code b := by
  change x.1.number = code ((x.2.join (cache b)).get (loc 0) == some (entry 0 true)) at h
  rw [Heap.join_comm d,cache,Heap.join_owned (Heap.get_cell (loc 0) (entry 0 b))] at h
  cases b <;> exact h

/-- This excludes every nonempty rectangle under any decomposition,
even when the local assertion is completely unrestricted. -/
theorem no_rectangle {r : Cap Word} (h : ∀ ⦃y⦄, r.has y → tracks y) (Q : Ctx Word) :
    ¬ Lower (Sep Q (· = flags)) r := by
  rintro ⟨_,l,s,T,d,rfl,_,e⟩
  change T = flags at e; subst T
  obtain ⟨x,hx⟩ := s.live
  have z (b : Bool) : x.1.number = code b :=
    tracks_attached (d hx ⟨b,rfl⟩) (h (l ⟨x,cache b,hx,⟨b,rfl⟩,rfl⟩))
  have bad := (z false).symm.trans (z true)
  contradiction

theorem buffered_no_common (n : Nat) (Q : Ctx Word) :
    ¬ Triple (Sep (AtRow (request n,Heap.emp)) (· = flags)) buffered
      (Lower (Sep Q (· = flags))) := by
  intro t
  obtain ⟨r,h,q⟩ := t.run (fixed_sees policy _) (starts n)
  refine no_rectangle ?_ Q q
  intro y hy
  obtain ⟨g,e⟩ := (outcomes h y).mp hy
  obtain ⟨b,w⟩ := (buffered_eval ..).mp e
  cases Option.some.inj w
  unfold tracks; simp only [cache,Heap.get_cell]
  cases g <;> rfl

theorem alloc_no_common (n : Nat) (w : Word) (Q : Ctx Word) :
    ¬ Triple (Sep (AtRow (request n,Heap.emp)) (· = flags)) (alloc w)
      (Lower (Sep Q (· = flags))) := by
  intro t
  obtain ⟨r,h,q⟩ := t.run (fixed_sees policy _) (starts n)
  refine no_rectangle ?_ Q q
  intro y hy
  obtain ⟨g,p,hp,e⟩ := (outcomes h y).mp hy
  cases Option.some.inj e
  have c : p = loc (code g) := (offers_cache ..).mp hp
  have ne : loc 0 ≠ p := by
    intro a
    have u := policy.clear hp
    rw [← a] at u
    simp [cache] at u
  unfold tracks
  simp only [Heap.get_other _ _ ne,cache,Heap.get_cell]
  rw [c]
  cases g <;> rfl

theorem no_independent_of_no_common {P Q : Ctx Word} {R : HCtx Word} {k : Comp Word}
    (bad : ¬ Triple P k (Lower (Sep Q R))) : ¬ Triple P k (Sep Q R) :=
  fun t => bad (t.weaken fun r g => ⟨r,Group.incl_refl _,g⟩)

theorem buffered_not_independent (n : Nat) :
    ¬ Triple (Sep (AtRow (request n,Heap.emp)) (· = flags)) buffered
      (Sep (replies emp) (· = flags)) :=
  no_independent_of_no_common (buffered_no_common n _)

theorem alloc_not_independent (n : Nat) (w : Word) :
    ¬ Triple (Sep (AtRow (request n,Heap.emp)) (· = flags)) (alloc w)
      (Sep (Upper (Atom fun v => pt v w)) (· = flags)) :=
  no_independent_of_no_common (alloc_no_common n w _)

/-- Adding the common zero-number receipts restores a common subfamily.
It cannot supply the missing cross-pairs for the *other* receipts. -/
theorem mixed_not_independent (n : Nat) :
    ¬ Triple (Sep (AtRow (request n,Heap.emp)) (· = flags)) mixed
      (Sep (replies emp) (· = flags)) := by
  intro t
  obtain ⟨r,h,s,T,d,e,q,g⟩ := t.run (fixed_sees policy _) (starts n)
  change T = flags at g; subst T
  have real : r.has (entry 2 true,cache false) := by
    apply (outcomes h _).mpr
    exact ⟨false,(either_eval ..).mpr (.inr ((buffered_eval ..).mpr ⟨true,rfl⟩))⟩
  rw [e] at real
  obtain ⟨x,f,hx,_,eq⟩ := real
  have num : x.1.number = 2 :=
    (congrArg (fun z : Row Word => z.1.number) eq).symm
  have he : x.2 = Heap.emp := upper_atom.mp ((replies_iff ..).mp q).1 hx
  have other : r.has (x.1,cache true) := by
    rw [e]
    exact ⟨x,_,hx,⟨true,rfl⟩,by simp [attach,he]⟩
  obtain ⟨b,hb⟩ := (outcomes h _).mp other
  have cacheEq : ∀ i, cache true = cache i → i = true := by
    intro i k
    have p := congrArg (fun f : Heap Word => f.get (loc 0)) k
    simp [cache] at p
    exact (congrArg Word.accepted p).symm
  rcases (either_eval ..).mp hb with a | a
  · rcases (either_eval ..).mp a with k|k
    all_goals
      have bad := congrArg (fun y : Row Word => y.1.number) (Option.some.inj k)
      change x.1.number = 0 at bad
      omega
  · obtain ⟨v,w⟩ := (buffered_eval ..).mp a
    obtain ⟨valEq,hm⟩ := Prod.mk.inj (Option.some.inj w)
    have t := cacheEq b hm
    subst b
    rw [valEq] at num
    exact (by decide : (3 : Nat) ≠ 2) num

/-- Dropping the two actual decision witnesses admits a service that
always says yes. This program preserves all row-wise format and heap facts. -/
def alwaysYes : Comp Word := constVal (entry 0 true)

theorem always_weak (n : Nat) :
    Prog alwaysYes ∧ Triple (AtRow (request n,Heap.emp)) alwaysYes
      (Upper (Atom (fun v h => ∃ b, reports emp b v h))) :=
  ⟨.constVal _,(Triple.const _ _).eachOut ⟨true,rfl,rfl⟩⟩

theorem always_loses_decision (j : Addr) (old : Word) (n : Nat) :
    ¬ Triple (AtRow (before j old n)) (submit alwaysYes j) (logged j n) := by
  have yes : Triple (AtRow (before j old n)) (submit alwaysYes j)
      (AtRow (after j n true)) := by
    unfold submit before
    apply Triple.dispatch
    exact ((Triple.const (before j old n) (entry 0 true)).eachOut (q := reports (pt j.val old) true)
      ⟨rfl,j,rfl,rfl⟩).bind (record_one j old n true)
  intro t
  obtain ⟨r,_,p,q⟩ := (yes.both t).test Allocator.allFree (before j old n) (fun _ => Iff.rfl)
  have bad : after j n false = after j n true :=
    (p (after j n false)).mp ((q (after j n false)).mpr (.inr rfl))
  have e := congrArg (fun y : Row Word => y.1.accepted) bad
  contradiction

theorem buffered_client (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (AtRow (before j old n)) R) (submit buffered j) (Sep (logged j n) R) :=
  buffered_ok.isolated j old n R

theorem direct_client (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (AtRow (before j old n)) R) (submit direct j) (Sep (logged j n) R) :=
  direct_ok.isolated j old n R

theorem mixed_client (j : Addr) (old : Word) (n : Nat) (R : HCtx Word) :
    Triple (Sep (AtRow (before j old n)) R) (submit mixed j) (Sep (logged j n) R) :=
  mixed_ok.isolated j old n R

theorem direct_independent (n : Nat) (R : HCtx Word) :
    Triple (Sep (AtRow (request n,Heap.emp)) R) direct
      (Sep (replies emp) R) := by
  apply ((direct_exact n).independent direct_ok.program (tight_atom _) R).weaken
  rintro _ ⟨s,T,d,e,p,g⟩
  have eq := atom_has.mp p; subst s
  exact ⟨core,T,d,e,core_ok,g⟩

/-- Non-vacuity and the observable relation on an actual two-cache call.
The theorem quantifies over all correlations between policies and inputs. -/
def arrivals (n : Nat) (old : Word) :=
  tensor (Group.one (before (loc 1) old n)) flags

theorem cache_input (old : Word) (n : Nat) :
    Sep (AtRow (before (loc 1) old n)) (· = flags) (arrivals n old) := by
  refine ⟨Group.one _,flags,?_,rfl,fun _ => Iff.rfl,rfl⟩
  rintro _ _ rfl ⟨b,rfl⟩ p
  by_cases e : p = loc 1
  · subst p
    have ne : loc 1 ≠ loc 0 := by
      intro k
      have bad : (1 : Nat) = 0 := congrArg (fun z : Addr => z.val.number) k
      contradiction
    exact .inr (Heap.get_other Heap.emp _ ne)
  · exact .inl (Heap.get_other Heap.emp _ e)

theorem four_results {k : Comp Word} (ok : Service k) {X : Collect Word}
    {n : Nat} {old : Word} (h : Sees X (arrivals n old)) :
    ∃ r, Sees (extend (submit k (loc 1)) X) r ∧
      ∀ z, r.has z ↔ ∃ b g, z = attach (after (loc 1) n b) (cache g) := by
  obtain ⟨r,hr,s,T,_,e,q,t⟩ := (ok.isolated _ _ _ _).run h (cache_input old n)
  change T = flags at t; subst T
  refine ⟨r,hr,fun z => ?_⟩
  rw [e]
  constructor
  · rintro ⟨y,_,hy,⟨g,rfl⟩,rfl⟩
    have b : y = after (loc 1) n true ∨ y = after (loc 1) n false := (q y).mp hy
    rcases b with rfl|rfl
    · exact ⟨true,g,rfl⟩
    · exact ⟨false,g,rfl⟩
  · rintro ⟨b,g,rfl⟩
    refine ⟨_,_,(q (after _ _ b)).mpr ?_,⟨g,rfl⟩,rfl⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl

end
end CSL.Receipt
