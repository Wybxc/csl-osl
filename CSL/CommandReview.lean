import CSL.CommandCopyBack
import CSL.CommandSettlement

/-! A payment review includes one pending state, a positive score
with a ledger and a rejected score with no ledger. Pending means
waiting forever in this sequential model. Only the whole group is
required to return. The second implementation uses a temporary cell. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

namespace Settlement
open Classical
variable {p a q r : Value Loc} {k : Int}

/-- The caller owns a ledger only for a positive review. The unit
marker has no other live data in this local contract. -/
def reviews (q r : Value Loc) (k : Int) : HCtx Loc :=
  Plus (Atom (pt q .unit))
    (Plus (Atom (hsep (pt q (.int 1)) (pt r (.int k)))) (Atom (pt q (.int 0))))

def review (q : Value Loc) : Cmd Loc :=
  [cmd| (while: *q == #() do skip) ;; *q := (0 < *q)]

def reviewVia (q : Value Loc) : Cmd Loc :=
  [cmd| (while: **q == #() do skip) ;; **q := (0 < **q)]

def stagedReview (q : Value Loc) : Cmd Loc :=
  [cmd| *q := alloc(*q) ;; {reviewVia q} ;; {copyFlag q}]

theorem review_source :
    Source (fun ι : Fin 1 → Loc => review (.loc (ι 0))) := by
  unfold review
  cmd_source

theorem stagedReview_source :
    Source (fun ι : Fin 1 → Loc => stagedReview (.loc (ι 0))) := by
  unfold stagedReview reviewVia copyFlag
  cmd_source

/-- The two live contributions share a single loop rule with the
silent contribution. The ledger is completely absent on rejection. -/
theorem review_spec (q r : Value Loc) (k : Int) :
    Triple (reviews q r k) (review q)
      (Plus (Atom (decision q r k true)) (Atom (decision q r k false))) := by
  let e := [operand| *q == #()]
  have idle : Atom (pt q .unit) ⊢ᶜ Upper (Atom (fun h => e h = some (.bool true))) := by
    intro s m
    exact upper_atom.mpr (fun h u => by simp [e,equal,load_one ((m h).mp u),val])
  have wait (n : Int) (F : HProp Loc) :
      Triple (Atom (hsep (pt q (.int n)) F)) (loop e Cmd.skip) (Atom (hsep (pt q (.int n)) F)) := by
    apply loop_done
    intro s m
    exact upper_atom.mpr (fun h u => by simp [e,equal,load_cell ((m h).mp u),val])
  have yes := wait 1 (pt r (.int k))
  have no := wait 0 emp
  rw [hsep_emp] at no
  apply (loop_invariant_sum idle (skip_spec _) (yes.plus no)).bind
  have done (n : Int) (F : HProp Loc) :
      Triple (Atom (hsep (pt q (.int n)) F)) [cmd| *q := (0 < *q)]
        (Atom (hsep (pt q (.bool (decide (0 < n)))) F)) := by
    apply assign
    intro h m
    simp [less,val,load_cell m]
  have paid := done 1 (pt r (.int k))
  have declined := done 0 emp
  rw [hsep_emp] at declined
  exact paid.plus declined

theorem review_call (q b : Loc) :
    agrees (Heap.cell q (.loc b)) (review (.loc b)) (reviewVia (.loc q)) := by
  have link (h : Heap Loc) (sep : h.disj (Heap.cell q (.loc b))) :
      (h.join (Heap.cell q (.loc b))).get q = some (.loc b) := by
    rw [Heap.join_comm sep]
    exact Heap.join_owned (Heap.get_cell ..)
  apply agrees_seq
  · apply Program.loop <;> repeat' constructor
  · apply agrees_loop
    · intro h m; simp [equal,val,load,link h m]
    · repeat' constructor
    · exact .skip
    · exact fun _ _ _ _ => rfl
  · intro h a m _
    funext z
    simp [store,slot,val,less,load,link h m]

private theorem scalar {x : Value Loc} {h : Heap Loc} (data : Literal x)
    (one : pt q x h) (y v) (hit : h.get y = some v) : Literal v := by
  obtain ⟨d,rfl,rfl⟩ := one
  by_cases t : y = d
  · subst y
    rw [Heap.get_cell] at hit
    exact Option.some.inj hit ▸ data
  · rw [Heap.cell,Heap.get_other _ _ t,Heap.get_emp] at hit
    contradiction

private theorem with_ledger {x : Value Loc} {h : Heap Loc} (data : Literal x)
    (own : hsep (pt q x) (pt r (.int k)) h) (y v) (hit : h.get y = some v) : Literal v := by
  obtain ⟨l,f,_,rfl,m,n⟩ := own
  change (l.get y).or (f.get y) = some v at hit
  cases e : l.get y with
  | none => rw [e] at hit; exact scalar (.int k) n y v hit
  | some w => rw [e] at hit; exact scalar data m y v (e.trans hit)

/-- Any provider meeting the joint review contract can be installed
this way. No property of its internal program other than Source and the
ordinary contract is used. The two flags are copied back by finite code. -/
theorem install_review {lib : (Fin 1 → Loc) → Cmd Loc} {body : Cmd Loc}
    (src : Source lib) (q : Loc) (r : Value Loc) (k : Int)
    (via : ∀ b, agrees (Heap.cell q (.loc b)) (lib (fun _ => b)) body)
    (spec : Triple (reviews (.loc q) r k) (lib (fun _ => q))
      (Plus (Atom (decision (.loc q) r k true)) (Atom (decision (.loc q) r k false)))) :
    let x := Value.loc q
    Triple (reviews x r k) [cmd| *x := alloc(*x) ;; {body} ;; {copyFlag x}]
      (Plus (Atom (decision x r k true)) (Atom (decision x r k false))) := by
  intro x
  have adapt b : agrees (Heap.cell q (.loc b))
      (lib (fun j => if j = (0 : Fin 1) then b else q)) body := by
    have pin : (fun j => if j = (0 : Fin 1) then b else q) = fun _ => b := by
      funext j; rw [ite_eq_left (Subsingleton.elim ..)]
    rw [pin]; exact via b
  have flags {s} (m : Plus (Atom (decision x r k true)) (Atom (decision x r k false)) s)
      (g) (u : s.has g) : refsInside q g ∧ ∃ b : Bool, g.get q = some (.bool b) := by
    obtain ⟨l,f,rfl,yes,no⟩ := plus_iff.mp m
    rcases u with good|bad
    · have v : hsep (pt x (.bool true)) (pt r (.int k)) g := (yes g).mp good
      exact ⟨.of_literals q (with_ledger (.bool true) v),true,load_cell v⟩
    · have v := (no g).mp bad
      simp only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp] at v
      exact ⟨.of_literals q (scalar (.bool false) v),false,load_one v⟩
  refine src.relocate (i := 0) (ι := fun _ => q) adapt spec ?_ ?_ id ?_ ?_
  · rintro s m
    obtain ⟨idle,active,rfl,i,others⟩ := plus_iff.mp m
    obtain ⟨ok,failed,rfl,y,n⟩ := plus_iff.mp others
    apply upper_atom.mpr
    intro h u
    have rest (j : Fin 1) (ne : j ≠ 0) : q ≠ q ∧ h.get q ≠ none :=
      (ne (Subsingleton.elim ..)).elim
    rcases u with wait|good|bad
    · have v := (i h).mp wait
      exact ⟨by rw [show h.get q = some .unit from load_one v]; simp,
        .of_literals q (scalar .unit v),rest⟩
    · have v := (y h).mp good
      exact ⟨by rw [show h.get q = some (.int 1) from load_cell v]; simp,
        .of_literals q (with_ledger (.int 1) v),rest⟩
    · have v := (n h).mp bad
      exact ⟨by rw [show h.get q = some (.int 0) from load_one v]; simp,
        .of_literals q (scalar (.int 0) v),rest⟩
  · exact fun _ m => upper_atom.mpr fun g u => (flags m g u).1
  · intro s m g u b ne gone a z
    obtain ⟨v,read⟩ := (flags m g u).2
    exact copyFlag_eval ne gone read a z
  · intro s m
    have eq : s.image id = s := Group.ext fun y =>
      ⟨by rintro ⟨_,t,rfl⟩; exact t,fun t => ⟨_,t,rfl⟩⟩
    rwa [eq]

theorem stagedReview_spec (q : Loc) (r : Value Loc) (k : Int) :
    let x := Value.loc q
    Triple (reviews x r k) (stagedReview x)
      (Plus (Atom (decision x r k true)) (Atom (decision x r k false))) := by
  intro x
  exact install_review review_source q r k (review_call q) (review_spec x r k)

theorem review_pending (q : Loc) (a : Allocator Loc) (z) :
    ¬ review (.loc q) (Heap.cell q .unit) a z := by
  let x := Value.loc q
  let h := Heap.cell q .unit
  have test : Atom (pt x .unit) ⊢ᶜ
      Upper (Atom (fun g => [operand| *x == #()] g = some (.bool true))) := by
    intro s m
    exact upper_atom.mpr (fun g t => by simp [equal,load_one ((m g).mp t),val])
  have silent := loop_no_exit test (skip_spec _) (fixed_sees a (Group.one h))
    (by rw [show x = .loc q from rfl,pt_loc,atom_one])
    (a := a) (h := h) ⟨rfl,h,rfl,rfl⟩
  rw [review,seq,extend_apply,Outcome.bind_mem]
  rintro (⟨_,bad⟩|⟨_,run,_⟩)
  · exact silent _ bad
  · exact silent _ run

/-- A nonempty pending contribution may be the whole input at a
particular fresh address. Even the weakest ordinary post fails there. -/
theorem pending_fiber {q b : Loc} (ne : b ≠ q) (Q : HCtx Loc) :
    let x := Value.loc q
    ¬ Triple (Atom (hsep (pt x (.loc b)) (pt (.loc b) .unit)))
      (reviewVia x ;; copyFlag x) Q := by
  intro x t
  let g := Heap.cell b .unit
  let f := Heap.cell q (.loc b)
  let a := Allocator.allFree (Loc := Loc)
  have dis : g.disj f := cell_disjoint ne _ _
  have input : Atom (hsep (pt x (.loc b)) (pt (.loc b) .unit)) (Group.one (g.join f)) := by
    apply upper_unique (cell_unique _ _ (pt_unique _ _))
    apply upper_atom.mpr
    rintro _ rfl
    exact ⟨_,_,dis.symm,Heap.join_comm dis,by simp [f,x],by simp [g]⟩
  obtain ⟨_,run⟩ := t.progress a input
  obtain ⟨_,u,_⟩ := seq_normal.mp run
  have localSafe := review_pending b (a.down f) none
  rw [review_call q b g a dis localSafe] at u
  have sim := (review_source.program (fun _ => b)).simulates a g f dis localSafe
  obtain ⟨_,e,_⟩ := (sim.2 _).mp u
  exact review_pending b (a.down f) _ e

end Settlement
end
end CSL.Cmd
