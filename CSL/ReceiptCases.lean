import CSL.Receipt
import CSL.Blind
import CSL.Witness

/-! Number selection is a nonempty choice over natural numbers.
The allocator only supplies storage. -/
namespace CSL.Receipt
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc]

def direct : Comp Loc := either (constVal (entry 0 true)) (constVal (entry 0 false))

def issue (n : Nat) (b : Bool) : Expr Loc :=
  [heap| let: p := ref #() in
    p <- (#n,{bool b}) ;; let: w := !p in Free p ;; w]

def buffered : Comp Loc :=
  (choose (choices (fun n => issue n true)) (choices (fun n => issue n false)) : Expr Loc).run

def mixed : Comp Loc := either direct buffered

theorem direct_code :
    fromInput (fun _ => choose [heap| (#0,#true)] [heap| (#0,#false)]) =
      direct (Loc := Loc) := by
  funext x a z; apply propext; apply exists_congr; intro b
  have e (d : Bool) : (Raw.binary Value.pair (Raw.val (.int 0)) (Raw.val (.bool d))).run x a z ↔
      constVal (entry 0 d) x a z := by rw [Raw.binary_val]; rfl
  cases b; exact e false; exact e true

theorem issue_run (n : Nat) (b : Bool) :
    (issue (Loc := Loc) n b).run = Scratch.run .unit (entry n b) (fun _ v => v) := by
  change (Raw.letIn (Raw.ref (Raw.val .unit)) fun p =>
    Raw.letIn (Raw.store (Raw.val p) (Raw.binary Value.pair
      (Raw.val (.int n)) (Raw.val (.bool b)))) fun _ =>
      Raw.letIn (Raw.load (Raw.val p)) fun w =>
        Raw.letIn (Raw.release (Raw.val p)) fun _ => Raw.val w).run = _
  simp only [Raw.binary_val,Raw.let_run,Raw.ref_val,Raw.store_val,Raw.load_val,
    Raw.free_val,Scratch.run,Scratch.fill,seq_assoc]
  rfl

theorem buffered_code :
    fromInput (fun _ => choose (choices (fun n => issue n true))
      (choices (fun n => issue n false))) = buffered (Loc := Loc) := by
  funext x a z; apply propext; apply exists_congr; intro b; cases b <;> rfl

theorem direct_ok : Service (direct (Loc := Loc)) where
  program := .either (.constVal _) (.constVal _)
  offer n := by
    apply Triple.either
    · exact (Triple.const _ _).eachOut ⟨⟨0,rfl⟩,rfl⟩
    · exact (Triple.const _ _).eachOut ⟨⟨0,rfl⟩,rfl⟩

private theorem issue_offer (v : Value Loc) (b : Bool) :
    Triple (AtRow (v,Heap.emp)) (choice fun n => (issue n b).run)
      (Upper (Atom (reports emp b))) := by
  have t (n : Nat) : Triple (AtRow (v,Heap.emp)) (issue n b).run
      (Upper (Atom (reports emp b))) := by
    rw [issue_run]
    exact Scratch.contract _ _ _ _ (fun _ => ⟨⟨n,rfl⟩,rfl⟩)
  apply (Triple.choice (B := fun _ => Upper (Atom (reports emp b))) t).weaken
  rintro _ ⟨s,rfl,u⟩; apply upper_atom.mpr
  rintro _ ⟨n,h⟩; exact upper_atom.mp (u n) h

theorem buffered_ok : Service (buffered (Loc := Loc)) where
  program := Expr.program _
  offer n := by
    rw [buffered,choose_run]
    exact (issue_offer _ true).either (issue_offer _ false)

theorem buffered_blind : Blind (buffered (Loc := Loc)) := by
  rw [buffered,choose_run]
  have h (b : Bool) : Blind (choice (fun n => (issue (Loc := Loc) n b).run)) := by
    apply Blind.choice; intro n; rw [issue_run]; exact Blind.scratch _ _ id
  apply Blind.choice; intro b; cases b
  · exact h false
  · exact h true

theorem buffered_independent (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (request n,Heap.emp)) R) buffered (Sep (replies emp) R) :=
  (buffered_ok.offer n).independent_of_blind buffered_ok.program buffered_blind R

/-- A named pair of actual responses shared by all groups of the mixed service. -/
def core : Cap Loc :=
  (Group.one (entry 0 true,Heap.emp)).union (Group.one (entry 0 false,Heap.emp))

theorem core_ok : replies emp (core (Loc := Loc)) := by
  refine plus_iff.mpr ⟨Group.one _,Group.one _,rfl,?_,?_⟩ <;>
    apply upper_atom.mpr <;> rintro _ rfl <;> exact ⟨⟨0,rfl⟩,rfl⟩

theorem direct_exact (n : Nat) :
    Triple (AtRow (request (Loc := Loc) n,Heap.emp)) direct (Atom (Function.curry core.has)) := by
  refine ((Triple.const _ _).either (Triple.const _ _)).weaken ?_
  intro _ h
  obtain ⟨s,t,rfl,p,q⟩ := plus_iff.mp h
  rw [(atRow_iff ..).mp p,(atRow_iff ..).mp q]; exact atom_has.mpr rfl

theorem replies_iff (F : HProp Loc) (r : Cap Loc) :
    replies F r ↔ Upper (Atom (fun v h => ∃ b, reports F b v h)) r ∧
      ∀ b, Lower (Upper (Atom (reports F b))) r := by
  unfold replies
  simp only [plus_iff,upper_atom,lower_upper_atom]
  constructor
  · rintro ⟨s,t,rfl,p,q⟩
    constructor
    · rintro _ (e|e)
      · exact ⟨true,p e⟩
      · exact ⟨false,q e⟩
    · intro b; cases b
      · obtain ⟨x,hx⟩ := t.live; exact ⟨x,.inr hx,q hx⟩
      · obtain ⟨x,hx⟩ := s.live; exact ⟨x,.inl hx,p hx⟩
  · rintro ⟨e,m⟩
    let part (b : Bool) : Cap Loc := ⟨fun y => r.has y ∧ row (reports F b) y,m b⟩
    refine ⟨part true,part false,?_,fun _ hy => hy.2,fun _ hy => hy.2⟩
    apply Group.ext; intro y
    constructor
    · intro hy
      obtain ⟨b,hb⟩ := e hy
      cases b
      · exact .inr ⟨hy,hb⟩
      · exact .inl ⟨hy,hb⟩
    · rintro (a|a) <;> exact a.1

theorem mixed_contract (n : Nat) :
    Triple (AtRow (request (Loc := Loc) n,Heap.emp)) mixed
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
    obtain ⟨x,hx,m⟩ := lower_upper_atom.mp (((replies_iff ..).mp (core_ok (Loc := Loc))).2 b)
    exact lower_upper_atom.mpr ⟨x,.inl hx,m⟩

theorem mixed_ok : Service (mixed (Loc := Loc)) :=
  ⟨.either direct_ok.program buffered_ok.program,
    fun n => (mixed_contract n).weaken (fun _ h => h.1)⟩

theorem mixed_common (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (request (Loc := Loc) n,Heap.emp)) R) mixed (Lower (Sep (replies emp) R)) :=
  (mixed_contract n).common mixed_ok.program
    (fun _ _ => ⟨core,core_ok,by
      intro _ h _
      obtain ⟨s,d,e⟩ := h.2
      exact (atom_has.mp e) ▸ d⟩) R

/-- Dropping the two actual decision witnesses admits a service that
always says yes. This program preserves all row-wise format and heap facts. -/
def alwaysYes : Comp Loc := constVal (entry 0 true)

theorem always_weak (n : Nat) :
    Prog (alwaysYes (Loc := Loc)) ∧ Triple (AtRow (request (Loc := Loc) n,Heap.emp)) alwaysYes
      (Upper (Atom (fun v h => ∃ b, reports emp b v h))) :=
  ⟨.constVal _,(Triple.const _ _).eachOut ⟨true,⟨0,rfl⟩,rfl⟩⟩

theorem always_loses_decision (j : Loc) (old : Value Loc) (n : Nat) :
    ¬ Triple (AtRow (before j old n)) (submit alwaysYes j) (logged j n) := by
  have yes : Triple (AtRow (before j old n)) (submit alwaysYes j)
      (AtRow (after j n true)) := by
    unfold submit before
    apply Triple.dispatch
    exact ((Triple.const (before j old n) (entry 0 true)).eachOut (q := reports (pt (Value.loc j) old) true)
      ⟨⟨0,rfl⟩,j,rfl,rfl⟩).bind (record_one j old n true)
  intro t
  obtain ⟨r,_,p,q⟩ := (yes.both t).test Allocator.allFree (before j old n) (fun _ => Iff.rfl)
  have bad : after j n false = after j n true :=
    (p (after j n false)).mp ((q (after j n false)).mpr (.inr rfl))
  simp [after,entry] at bad

theorem buffered_client (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R) (submit buffered j) (Sep (logged j n) R) :=
  buffered_ok.isolated j old n R

theorem direct_client (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R) (submit direct j) (Sep (logged j n) R) :=
  direct_ok.isolated j old n R

theorem mixed_client (j : Loc) (old : Value Loc) (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (before j old n)) R) (submit mixed j) (Sep (logged j n) R) :=
  mixed_ok.isolated j old n R

theorem direct_independent (n : Nat) (R : HCtx Loc) :
    Triple (Sep (AtRow (request n,Heap.emp)) R) direct
      (Sep (replies emp) R) := by
  apply ((direct_exact n).independent direct_ok.program (tight_atom _) R).weaken
  rintro _ ⟨s,T,d,e,p,g⟩
  have eq := atom_has.mp p; subst s
  exact ⟨core,T,d,e,core_ok,g⟩

/-- Arbitrary distinct caller locations. No numbering of addresses is used. -/
def cache (p : Loc) (b : Bool) : Heap Loc := Heap.cell p (.bool b)
def flags (p : Loc) : Group (Heap Loc) := ⟨fun f => ∃ b, f = cache p b,_,false,rfl⟩
def arrivals (j p : Loc) (n : Nat) (old : Value Loc) :=
  tensor (Group.one (before j old n)) (flags p)

theorem cache_input {j p : Loc} (d : j ≠ p) (old : Value Loc) (n : Nat) :
    Sep (AtRow (before j old n)) (· = flags p) (arrivals j p n old) := by
  refine ⟨Group.one _,flags p,?_,rfl,fun _ => Iff.rfl,rfl⟩
  rintro _ _ rfl ⟨b,rfl⟩
  exact cell_disjoint d _ _

theorem four_results {k : Comp Loc} (ok : Service k) {X : Collect Loc}
    {j p : Loc} (d : j ≠ p) {n : Nat} {old : Value Loc} (h : Sees X (arrivals j p n old)) :
    ∃ r, Sees (extend (submit k j) X) r ∧
      ∀ z, r.has z ↔ ∃ b g, z = attach (after j n b) (cache p g) := by
  obtain ⟨r,hr,s,T,_,e,q,t⟩ := (ok.isolated _ _ _ _).run h (cache_input d old n)
  change T = flags p at t; subst T
  refine ⟨r,hr,fun z => ?_⟩
  rw [e]
  constructor
  · rintro ⟨y,_,hy,⟨g,rfl⟩,rfl⟩
    have b : y = after j n true ∨ y = after j n false := (q y).mp hy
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
