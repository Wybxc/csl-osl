import CSL.Intervals
import CSL.NumberingCases
import CSL.Reflection

/-! Posting the replies that have arrived. A unit message stands for
an outstanding request. The client waits on that branch and must not
inspect its ledger. We infer the exact producer contract for joint
numbering and coverage of both decisions. -/
namespace CSL.Numbering
open Receipt HeapLang Classical
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {f k : Comp Loc} {P : Ctx Loc}

def finalize (j : Loc) : Comp Loc :=
  withParam (fun p x => [heap| if: x = #() then {diverge} else (p <- x ;; !p)]) (.loc j)

theorem finalize_prog (j : Loc) : Prog (finalize j) := withParam_prog _ _

theorem finalize_eval (j : Loc) (v : Value Loc) (h : Heap Loc) (a : Allocator Loc) (z) :
    finalize j (v,h) a z ↔
      if v = .unit then False else
      match h.get j with
      | none => z = none
      | some _ => z = some (v,h.put j (some v)) := by
  change (Raw.ifThenElse (Raw.equal (Raw.val v) (Raw.val .unit)) Raw.diverge
    (Raw.letIn (Raw.store (Raw.val (.loc j)) (Raw.val v)) fun _ =>
      (Raw.load (Raw.val (.loc j))))).run (v,h) a z ↔ _
  rw [Raw.equal,Raw.binary_val,Raw.if_bool]
  by_cases u : v = .unit
  · simp [u]; exact id
  simp only [u,decide_false,Bool.false_eq_true,ite_false,Raw.seq_run,Raw.store_val,Raw.load_val]
  cases m : h.get j with
  | none =>
    rw [seq,extend_apply,Outcome.bind_mem]
    simp [CSL.write,access_missing m]
  | some w =>
    have set (y) : CSL.write (.loc j) v (v,h) a y ↔ y = some (.unit,h.put j (some v)) :=
      access_hit m (fun _ => (.unit,some v)) v a y
    rw [seq_single _ set,CSL.read,access_hit (Heap.get_put ..)]
    simp

theorem finalize_blind (j : Loc) : Blind (finalize j) := by
  rintro ⟨v,h⟩ a b
  funext z; apply propext; rw [finalize_eval,finalize_eval]

theorem posted_same (j : Loc) :
    Both (posted j) sameNumber =
      Both (Alt fun n => Upper (Atom fun v h => numbered v n ∧ pt (.loc j) v h))
        (AllOf fun b => Lower (Upper (Atom fun v _ => ∃ n, v = entry n b))) := by
  funext r; apply propext
  constructor
  · rintro ⟨⟨u,w⟩,n,s⟩
    exact ⟨⟨n,upper_atom.mpr (fun _ m => ⟨upper_atom.mp s m,(upper_atom.mp u m).2⟩)⟩,w⟩
  · rintro ⟨⟨n,s⟩,w⟩
    exact ⟨⟨upper_atom.mpr (fun _ m =>
      ⟨⟨n,(upper_atom.mp s m).1⟩,(upper_atom.mp s m).2⟩),w⟩,
      n,upper_atom.mpr (fun _ m => (upper_atom.mp s m).1)⟩

private theorem bound (j : Loc) (n : Nat) (v : Value Loc) (h : Heap Loc) :
    BoundedBy (AtRow (v,h)) (finalize j) (fun u l => numbered u n ∧ pt (.loc j) u l) ↔
      v = .unit ∨ (numbered v n ∧ ∃ w, pt (.loc j) w h) := by
  rw [(finalize_prog j).bound_at]
  by_cases skip : v = .unit
  · exact ⟨fun _ => .inl skip,fun _ z t => False.elim (by simp [finalize_eval,skip] at t)⟩
  constructor
  · intro t
    cases own : h.get j with
    | none =>
      obtain ⟨_,e,_⟩ := t none (by simp [finalize_eval,skip,own])
      cases e
    | some w =>
      obtain ⟨_,e,m,u⟩ := t (some (v,h.put j (some v))) (by simp [finalize_eval,skip,own])
      cases Option.some.inj e
      have now : h.put j (some v) = Heap.cell j v := by simpa only [pt_loc] using u
      refine .inr ⟨m,w,j,rfl,?_⟩
      calc
        h = (h.put j (some v)).put j (some w) := by rw [Heap.put_put,Heap.put_same own]
        _ = Heap.cell j w := by rw [now]; simp [Heap.cell]
  · rintro (bad|⟨m,w,q,eq,rfl⟩) z p
    · exact False.elim (skip bad)
    cases Value.loc.inj eq
    rw [finalize_eval,ite_eq_right skip,Heap.get_cell] at p
    refine ⟨_,p,m,j,rfl,?_⟩
    simp [Heap.cell]

private theorem hit (j : Loc) (b : Bool) (v : Value Loc) (h : Heap Loc) :
    Triple (AtRow (v,h)) (finalize j) (Lower (Upper (Atom fun u _ => ∃ n, u = entry n b))) ↔
      (∃ n, v = entry n b) ∧ ∃ w, h.get j = some w := by
  constructor
  · intro t
    obtain ⟨r,e,q⟩ := t.test .allFree (v,h) (fun _ => Iff.rfl)
    obtain ⟨x,m,n⟩ := lower_upper_atom.mp q
    have p := (e.mem x).mpr m
    rw [finalize_eval] at p
    split at p
    · contradiction
    cases own : h.get j with
    | none => rw [own] at p; cases p
    | some w =>
      rw [own] at p
      cases Option.some.inj p
      exact ⟨n,w,rfl⟩
  · rintro ⟨⟨n,rfl⟩,w,m⟩
    have one : Triple (AtRow (entry n b,h)) (finalize j)
        (AtRow (entry n b,h.put j (some (entry n b)))) := by
      apply Triple.point
      intro a z; simp [finalize_eval,m,entry]
    exact one.weaken (fun _ p =>
      lower_upper_atom.mpr ⟨(entry n b,h.put j (some (entry n b))),(p _).mpr rfl,n,rfl⟩)

/-- No ledger is needed on an outstanding branch. All actual replies
have a common number. The two required decisions can arrive separately. -/
def prepared (j : Loc) : Ctx Loc :=
  Both (Alt fun n => Upper (Atom fun v h =>
    v = .unit ∨ (numbered v n ∧ ∃ w, pt (.loc j) w h)))
    (AllOf fun b => Lower (Upper (Atom fun v _ => ∃ n, v = entry n b)))

/-- This is the whole weakest precondition, from an arbitrary visible
group. The hit part does not have to repeat the ownership requirement. -/
theorem finalize_wp (j : Loc) :
    wp (finalize j) (Both (posted j) sameNumber) = prepared j := by
  rw [posted_same,wp_bounds_hits]
  simp only [bound,hit]
  funext r; apply propext
  constructor
  · rintro ⟨m,q⟩
    refine ⟨m,?_⟩
    intro b
    obtain ⟨x,h,u⟩ := lower_upper_atom.mp (q b)
    exact lower_upper_atom.mpr ⟨x,h,u.1⟩
  · rintro ⟨⟨n,m⟩,q⟩
    refine ⟨⟨n,m⟩,?_⟩
    intro b
    obtain ⟨⟨v,h⟩,a,t⟩ := lower_upper_atom.mp (q b)
    change ∃ k, v = entry k b at t
    obtain ⟨k,rfl⟩ := t
    refine lower_upper_atom.mpr ⟨_,a,⟨k,rfl⟩,?_⟩
    rcases upper_atom.mp m a with bad|⟨_,w,u⟩
    · cases bad
    · have e : h = Heap.cell j w := by simpa only [pt_loc] using u
      exact ⟨w,by rw [e]; exact Heap.get_cell ..⟩

/-- Here the public obligation is necessary even for the uncut
specification because finalization is blind to the policy. -/
theorem finalize_iff (j : Loc) :
    Triple P (f ;; finalize j) (Both (posted j) sameNumber) ↔ Triple P f (prepared j) := by
  rw [← finalize_wp,← cut_iff_wp]
  exact ⟨fun t => t.cut_of_blind (finalize_blind _),fun t => (cut_iff.mp t).1⟩

/-- Return the ledger reservation on a pending path. On an answered
path, keep the caller's request number and the service's decision. -/
def prepare (k : Comp Loc) (j : Loc) : Comp Loc :=
  either (CSL.free (.loc j)) (input fun x => k ;; input fun y =>
    (Raw.binary Value.pair (Raw.val x) (Raw.project false (Raw.val y))).run)

/-- The two inputs are lexical parameters. The service gets only x. -/
theorem prepare_code (u : Var → Expr Loc) (j : Loc) :
    withParam (fun p x => HeapLang.choose [heap| Free p]
      [heap| let: y := {invoke u (var x)} in (x,Snd y)]) (.loc j) =
    prepare (fromInput u) j := by
  funext x a z; apply propext; apply exists_congr; intro d
  obtain ⟨v,h⟩ := x
  cases d
  · change (Raw.letIn (Raw.call (fromInput u) (fromInput_prog u) (Raw.val v)) fun y =>
      Raw.binary Value.pair (Raw.val v) (Raw.project false (Raw.val y))).run (v,h) a z ↔ _
    rw [Raw.let_run,Raw.call_val]
    rfl
  · exact congrFun (congrFun (congrFun (Raw.free_val (.loc j)) (v,h)) a) z |>.to_iff

theorem prepare_prog (ok : Service k) (j : Loc) : Prog (prepare k j) :=
  (Prog.free _).either (.input fun _ => .seq ok.program (.input fun _ => Raw.Expr.program _))

/-- The empty output heap really occurs at the intermediate point. -/
theorem prepare_one (ok : Service k) (j : Loc) (old : Value Loc) (n : Nat) :
    Triple (AtRow (before j old n)) (prepare k j)
      (Plus (UnitAtom emp) (Plus (AtRow (entry n true,Heap.cell j old))
        (AtRow (entry n false,Heap.cell j old)))) := by
  apply Triple.either
  · simpa only [atom_cell,before] using Triple.free (.loc j) old (request n)
  apply Triple.dispatch
  apply (ok.framed j old n).bind
  have answer (b : Bool) :
      Triple (Upper (Atom (reports (pt (.loc j) old) b)))
        (input fun y => (Raw.binary Value.pair (Raw.val (request n))
          (Raw.project false (Raw.val y))).run) (AtRow (entry n b,Heap.cell j old)) := by
    apply Triple.only (q := fun v h => (v,h) = (entry n b,Heap.cell j old)) _ (fun _ e => e)
    apply Triple.rows
    rintro ⟨v,h⟩ ⟨e,m⟩
    change ∃ i, v = entry i b at e
    obtain ⟨i,rfl⟩ := e
    have eq : h = Heap.cell j old := by simpa only [pt_loc] using m
    subst h
    apply Triple.dispatch
    apply Triple.eachOut (q := fun v h => (v,h) = (entry n b,Heap.cell j old))
      (y := (entry n b,Heap.cell j old)) _ rfl
    apply Triple.point
    intro a z
    simp only [entry,Raw.project_pair,Bool.false_eq_true,ite_false,Raw.binary_val]
    rfl
  exact (answer true).plus (answer false)

/-- The producer contract still holds when the previous contents of
the ledger differ between calls sharing a single request number. -/
theorem prepare_spec (ok : Service k) (j : Loc) :
    Triple (pending j) (prepare k j) (prepared j) := by
  apply Triple.alt
  intro n
  apply (Triple.alt (A := fun w => AtRow (before j w n))
    (fun w => (prepare_one ok j w n).weaken
      (Q' := Both (Upper (Atom fun v h => v = .unit ∨ (numbered v n ∧ ∃ t, pt (.loc j) t h)))
        (AllOf fun b => Lower (Upper (Atom fun v _ => ∃ k, v = entry k b)))) ?_)).fusion.weaken
  · rintro r ⟨I,⟨i⟩,s,rfl,p⟩
    refine ⟨⟨n,upper_atom.mpr ?_⟩,?_⟩
    · rintro x ⟨l,h⟩; exact upper_atom.mp (p l).1 h
    · intro b
      obtain ⟨x,m,u⟩ := lower_upper_atom.mp ((p i).2 b)
      exact lower_upper_atom.mpr ⟨x,⟨i,m⟩,u⟩
  · intro r contributions
    obtain ⟨s,t,rfl,u,a⟩ := plus_iff.mp contributions
    obtain ⟨m,l,rfl,e,d⟩ := plus_iff.mp a
    rw [atRow_iff] at e d
    subst m l
    refine ⟨upper_atom.mpr ?_,?_⟩
    · rintro x (p|rfl|rfl)
      · exact .inl ((u x).mp p).1
      · exact .inr ⟨⟨true,rfl⟩,_,j,rfl,rfl⟩
      · exact .inr ⟨⟨false,rfl⟩,_,j,rfl,rfl⟩
    · intro b
      cases b
      · exact lower_upper_atom.mpr ⟨(entry n false,_),.inr (.inr rfl),n,rfl⟩
      · exact lower_upper_atom.mpr ⟨(entry n true,_),.inr (.inl rfl),n,rfl⟩

theorem finalized_batch (ok : Service k) (j : Loc) (R : HCtx Loc) :
    Triple (Sep (Fusion (pending j)) R) (prepare k j ;; finalize j)
      (Sep (Both (posted j) (AllOf fun n =>
        Cond (fun v _ => numbered v n) (posted j))) R) := by
  have spec := (finalize_iff j).mpr (prepare_spec ok j)
  exact batch ((prepare_prog ok j).seq (finalize_prog j))
    (spec.weaken (fun _ h => h.1)) (spec.weaken (fun _ h => h.2)) R

end
end CSL.Numbering
