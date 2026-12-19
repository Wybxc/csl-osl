import CSL.CommandReview
import CSL.CommandSettlementCases
import CSL.CommandReplacement

/-! The review and the ticket supplier are independent choices of
implementation. An intake command constructs the joint precondition
from a single ordinary request. The caller may then run any suffix. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c d : Cmd Loc} {p a q r : Value Loc}
  {k n : Int} {P Q : HCtx Loc}

/-- Rejections and pending requests relinquish their ledger access. -/
def intake (q r : Value Loc) : Cmd Loc :=
  [cmd| choose(free(r),choose((*q := 1),(free(r) ;; *q := 0)))]

theorem intake_spec (q r : Value Loc) (k : Int) :
    Triple (Atom (request q r k)) (intake q r) (reviews q r k) := by
  have giveUp : Triple (Atom (request q r k)) [cmd| free(r)] (Atom (pt q .unit)) := by
    rw [request,hsep_comm]
    exact ((dispose_upper r (.int k) (pt q .unit)).strengthen
      (fun s m => ⟨s,Group.incl_refl _,m⟩)).weaken (upper_unique (pt_unique _ _))
  have approve := assign (pt r (.int k)) q .unit (.int 1) (e := val _) (fun _ _ => rfl)
  have reject := assign emp q .unit (.int 0) (e := val _) (fun _ _ => rfl)
  rw [hsep_emp,hsep_emp] at reject
  exact giveUp.either (approve.either (giveUp.bind reject))

def process (p q r : Value Loc) (check prepare : Cmd Loc) : Cmd Loc :=
  (intake q r ;; check) ;; settle p q r prepare

theorem process_source {m : Nat} {check : (Fin m → Loc) → Cmd Loc}
    {prepare : (Fin 2 → Loc) → Cmd Loc} (w : Fin m → Fin 4)
    (reviewed : Source check) (ticketed : Source prepare) :
    Source (fun ι : Fin 4 → Loc =>
      process (.loc (ι 0)) (.loc (ι 2)) (.loc (ι 3)) (check (ι ∘ w))
        (prepare (fun j => ι j.castSucc.castSucc))) := by
  have left := reviewed.reindex w
  have right := ticketed.reindex (fun j => j.castSucc.castSucc)
  unfold process intake settle
  cmd_source

theorem intake_program (q r : Value Loc) : Program (intake q r) := by
  unfold intake
  repeat' first | apply Program.either | constructor

/-- No store is shared between the review and the client.
Both actual decisions must be possible despite the silent input. -/
theorem process_spec
    (checks : Triple (reviews q r k) c
      (Plus (Atom (decision q r k true)) (Atom (decision q r k false))))
    (makes : Triple (Atom (request p a n)) d (Upper (Atom (ticket p a n))))
    (pc : Program c) (pd : Program d) :
    Triple (Upper (Atom (hsep (request p a n) (request q r k)))) (process p q r c d)
      (Plus (Atom (hsep (request p a n) (decision q r (k+n) true)))
        (Atom (hsep (request p a n) (decision q r k false)))) := by
  have start := independent ((intake_spec q r k).bind checks) ((intake_program q r).seq pc) tight_plus
    (Atom (request p a n))
  rw [sep_comm _ (Atom (request p a n)),sep_comm _ (Atom (request p a n))] at start
  apply (start.bind (settle_spec p a q r n k makes pd)).strengthen
  rw [hsep_comm,← resource_upper_atom,request,← resource_unique (cell_unique _ _ (pt_unique _ _))]
  exact resource_mono (upper_unique (cell_unique _ _ (pt_unique _ _)))

theorem process_live (p a q r : Loc) (n k : Int) (disjoint : [p,a,q,r].Nodup) :
    ∃ h, hsep (request (.loc p) (.loc a) n) (request (.loc q) (.loc r) k) h := by
  rw [request,hsep_assoc,request]
  have last : pt (.loc r) (.int k) (Heap.cell r (.int k)) := ⟨_,rfl,rfl⟩
  refine ⟨_,cell_intro ?_ (cell_intro ?_ (cell_intro ?_ last))⟩
  all_goals
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or,List.nodup_nil,and_true] at disjoint
    simp_all [Heap.cell,Heap.put]


/-- Each individual request generates the whole review group under
its own policy. The exact two decisions then certify replacement
ahead of any suffix, with arbitrary additional heap resources. -/
theorem replace_with_intake (q r : Value Loc) (pc : Program c) (pd : Program d)
    (left : ∀ k, Triple (reviews q r k) c
      (Plus (Atom (decision q r k true)) (Atom (decision q r k false))))
    (right : ∀ k, Triple (reviews q r k) d
      (Plus (Atom (decision q r k true)) (Atom (decision q r k false))))
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ k, hsep (request q r k) (fun _ => True) h)))
    (suffix : Cmd Loc) :
    Triple P ((intake q r ;; c) ;; suffix) Q ↔ Triple P ((intake q r ;; d) ;; suffix) Q := by
  have package {check : Cmd Loc} (k : Int) (service : Triple (reviews q r k) check
      (Plus (Atom (decision q r k true)) (Atom (decision q r k false)))) :
      Triple (Upper (Atom (request q r k))) (intake q r ;; check)
        (Atom (fun h => decision q r k true h ∨ decision q r k false h)) := by
    apply ((intake_spec q r k).bind service).consequence
    · exact upper_unique (cell_unique _ _ (pt_unique _ _))
    intro s m
    obtain ⟨u,v,rfl,a,b⟩ := plus_iff.mp m
    exact fun h => or_congr (a h) (b h)
  exact replace_local ((intake_program q r).seq pc) ((intake_program q r).seq pd)
    (fun k => package k (left k)) (fun k => package k (right k)) cover suffix

end
end CSL.Cmd.Settlement
