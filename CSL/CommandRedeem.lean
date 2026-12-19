import CSL.CommandVouchers

/-! A real traversal, with a choice on each removed voucher. Track
all attainable balances, including interior ones. A contribution
exists for every count, even when balances coincide. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {act : Cmd Loc}

/-- The positive counts are obtained by redeeming now, and zero by
skipping now. The overlapping ranges refer to the same whole heaps. -/
private theorem combine (A : Int → HProp Loc) (k v : Int) (n : Nat) :
    Plus (SumOf (fun j : Fin (n+1) => Atom (A (k + v + j.val * v))))
      (SumOf (fun j : Fin (n+1) => Atom (A (k + j.val * v)))) ⊢ᶜ
    SumOf (fun j : Fin (n+2) => Atom (A (k + j.val * v))) := by
  intro r m
  obtain ⟨yes,no,rfl,p,q⟩ := plus_iff.mp m
  obtain ⟨a,y⟩ := (sumOf_atom _ _).mp p
  obtain ⟨b,z⟩ := (sumOf_atom _ _).mp q
  have step (j : Fin (n+1)) :
      k + j.succ.val * v = k + v + j.val * v := by
    simp only [Fin.val_succ,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega
  apply (sumOf_atom _ _).mpr
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact b 0
    | succ j => rw [step]; exact a j
  · intro h
    constructor
    · rintro (t|t)
      · obtain ⟨j,u⟩ := (y h).mp t
        exact ⟨j.succ,by rwa [step]⟩
      · obtain ⟨j,u⟩ := (z h).mp t
        exact ⟨j.castSucc,u⟩
    · rintro ⟨i,t⟩
      cases i using Fin.cases with
      | zero => exact .inr ((z h).mpr ⟨0,t⟩)
      | succ j =>
        rw [step] at t
        exact .inl ((y h).mpr ⟨j,t⟩)


/-- Counted loop rule. Each iteration reduces the outstanding count
and contributes both a credited and an uncredited group. There is no
per-heap progress premise. The terminal group is fixed at each balance. -/
theorem counted_loop {e : Expr Loc} {body : Cmd Loc}
    (P : Nat → Int → HCtx Loc) (B : Int → HProp Loc) (v : Int)
    (test : ∀ n k, P n k ⊢ᶜ Upper (Atom (fun h => e h = some (.bool (decide (n ≠ 0))))))
    (done : ∀ k, P 0 k ⊢ᶜ Atom (B k))
    (step : ∀ n k, Triple (P (n+1) k) body (Plus (P n (k+v)) (P n k)))
    (n : Nat) (k : Int) :
    Triple (P n k) (loop e body)
      (SumOf fun j : Fin (n+1) => Atom (B (k + j.val * v))) := by
  induction n generalizing k with
  | zero =>
    apply Triple.weaken (loop_done (test 0 k) _)
    intro u t
    have full := done k t
    refine ⟨fun _ => u,?_,?_⟩
    · apply Group.ext
      intro h
      exact ⟨fun a => ⟨0,a⟩,by rintro ⟨_,m⟩; exact m⟩
    · intro i
      simpa only [show i.val = 0 by omega,Int.natCast_zero,Int.zero_mul,Int.add_zero]
        using full
  | succ n ih =>
    refine loop_more (test (n+1) k) (step n k) ?_
    exact ((ih (k+v)).plus (ih k)).weaken (combine B k v n)

namespace Vouchers
variable (head p : Value Loc)

/-- The working slot becomes available again before the service call.
A skipped redemption still consumes the voucher. -/
def drain (head p : Value Loc) (act : Cmd Loc) : Cmd Loc :=
  [cmd| while: (*head == #()) == #false do ({pop head p} ;; choose({act},skip))]

theorem drain_source {m : Nat} {work : (Fin m → Loc) → Cmd Loc}
    (src : Source work) (i j : Fin m) :
    Source (fun κ => drain (.loc (κ i)) (.loc (κ j)) (work κ)) := by
  unfold drain pop
  cmd_source

theorem drain_program (pc : Program act) : Program (drain head p act) :=
  .loop (.equal (.equal (.load (.val _)) (.val _)) (.val _))
    (.seq (.seq (.store (.val _) (.load (.val _)))
      (.seq (.store (.val _) (.load (.load (.val _))))
        (.seq (.free (.load (.val _))) (.store (.val _) (.val _)))))
      (pc.either .skip))

private theorem pop_frame (n : Nat) (F : HProp Loc) :
    Triple (Upper (Atom (hsep (stock head (n+1)) (hsep (pt p .unit) F))))
      (pop head p) (Upper (Atom (hsep (stock head n) (hsep (pt p .unit) F)))) := by
  have t := frame (pop_spec head p n)
    (.seq (.store (.val _) (.load (.val _))) (.seq (.store (.val _) (.load (.load (.val _))))
      (.seq (.free (.load (.val _))) (.store (.val _) (.val _))))) F
  simpa only [resource_upper_atom,hsep_assoc,hsep_swap (pt p _) (stock head _)] using t

/-- The balance contract is the only information used about the
payment action. It can allocate. Each admissible initial heap yields
the entire stated set, with no bound shared across different counts. -/
theorem drain_spec (F : Int → HProp Loc) (v : Int) (pc : Program act)
    (one : ∀ k, ∀ ⦃h g⦄, F k h → F k g → h = g)
    (pay : ∀ k, Triple (Upper (Atom (hsep (pt p .unit) (F k)))) act
      (Upper (Atom (hsep (pt p .unit) (F (k+v)))))) (n : Nat) (k : Int) :
    Triple (Upper (Atom (hsep (stock head n) (hsep (pt p .unit) (F k)))))
      (drain head p act)
      (SumOf fun j : Fin (n+1) => Atom
        (hsep (pt head .unit) (hsep (pt p .unit) (F (k + j.val * v))))) := by
  apply counted_loop
    (fun i j => Upper (Atom (hsep (stock head i) (hsep (pt p .unit) (F j)))))
    (fun j => hsep (pt head .unit) (hsep (pt p .unit) (F j))) v
    (fun i _ => more head i _) (fun j => upper_unique
      (cell_unique head .unit (cell_unique p .unit (one j))))
  intro i j
  have credit := frame (pay j) pc (stock head i)
  rw [resource_upper_atom,resource_upper_atom,hsep_comm _ (stock head i),
    hsep_comm _ (stock head i)] at credit
  exact (pop_frame head p i (F j)).bind (credit.either (skip_spec _))

end Vouchers
end
end CSL.Cmd
