import CSL.CommandForward
import CSL.CommandSettlementCases

/-! One caller, two preparation libraries and a ledger whose physical
address comes from a caller-owned cell. The switch and the ledger
address may vary together with the amount and approval. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c d : (Fin 2 → Loc) → Cmd Loc}

/-- The fifth entry now holds the account pointer. The account itself
is owned only on approval. -/
def account (κ : Fin 5 → Loc) (r : Loc) (n k : Int) (b m : Bool) : HProp Loc :=
  hsep (pt (.loc (κ 4)) (.loc r))
    (order (.loc (κ 0)) (.loc (κ 1)) (.loc (κ 2)) (.loc (κ 3)) (.loc r) n k b m)

/-- Both providers keep their original contracts. There is one source
command for all physical accounts, including ones unknown at link time. -/
theorem route (left : Source c) (right : Source d)
    (providers : ∀ b (θ : Fin 2 → Loc) i,
      Triple (Atom (request (.loc (θ 0)) (.loc (θ 1)) i)) (cond b c d θ)
        (Upper (Atom (ticket (.loc (θ 0)) (.loc (θ 1)) i)))) :
    ∃ run : (Fin 5 → Loc) → Cmd Loc, Source run ∧ ∀ κ r n k b m,
      Triple (Upper (Atom (account κ r n k b m))) (run κ)
        (Atom (account κ r n (k+n) b m)) := by
  let args := fun (i : Fin 5) (κ : Fin 5 → Loc) =>
    if i = 4 then load (val (.loc (κ 4))) else val (.loc (κ i))
  have operands (i) : Operand (args i) := by
    by_cases h : i = 4
    · simp only [args,h,↓reduceIte]
      exact .load (.port 4)
    · simp only [args,h,↓reduceIte]
      exact .port i
  obtain ⟨run,source,link⟩ := (postVia_source left right).indirect_frame operands
  refine ⟨run,source,?_⟩
  intro κ r n k b m
  let ι := fun i : Fin 5 => if i = 4 then r else κ i
  let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
  let θ := ι ∘ w
  have read (i f) (q : pt (.loc (κ 4)) (.loc r) f) :
      args i κ f = some (.loc (ι i)) := by
    by_cases h : i = 4
    · simp only [args,ι,h,↓reduceIte]
      exact load_cell (F := emp) (by rwa [hsep_emp])
    · simp only [args,ι,h,↓reduceIte,val]
  have made : Program (cond m (c θ) (d θ)) := by
    cases m
    · exact right.program θ
    · exact left.program θ
  have service : Triple (Atom (request (.loc (κ 1)) (.loc (κ 2)) n))
      (cond m (c θ) (d θ)) (Upper (Atom (ticket (.loc (κ 1)) (.loc (κ 2)) n))) := by
    cases m
    · exact providers false θ n
    · exact providers true θ n
  have one := postVia_spec (.loc (κ 0)) (.loc (κ 1)) (.loc (κ 2)) (.loc (κ 3))
    (.loc r) n k b m made service
  have whole := (link κ ι _ (Q := Upper (Atom
    (order (.loc (κ 0)) (.loc (κ 1)) (.loc (κ 2)) (.loc (κ 3)) (.loc r) n (k+n) b m)))
    read (one.weaken (fun u t => ⟨u,Group.incl_refl u,t⟩))).1
  rw [resource_upper_atom,resource_upper_atom,hsep_comm _ (pt _ _),
      hsep_comm _ (pt _ _)] at whole
  exact whole.weaken (upper_unique (cell_unique _ _ (order_single _ _ _ _ _ _ _ _ _)))

/-- The addresses and switch bits in different input records need
not agree. The entire family can retain an independent caller frame. -/
theorem routed_batch {I : Type} [Nonempty I] {run : Cmd Loc} (prog : Program run)
    (κ : Fin 5 → Loc)
    (spec : ∀ r n k b m, Triple (Upper (Atom (account κ r n k b m))) run
      (Atom (account κ r n (k+n) b m)))
    (ledger : I → Loc) (amount balance : I → Int) (approved mode : I → Bool)
    (privateData : I → HCtx Loc) (R : HCtx Loc) :
    let batch := fun (values : I → Int) => SumOf fun i =>
      Sep (Atom (account κ (ledger i) (amount i) (values i) (approved i) (mode i)))
        (privateData i)
    Triple (Sep (batch balance) R) run
      (Sep (batch (fun i => balance i + amount i)) R) :=
  batch_frame
    (A := fun i => account κ (ledger i) (amount i) (balance i) (approved i) (mode i))
    (B := fun i => account κ (ledger i) (amount i) (balance i + amount i)
      (approved i) (mode i))
    prog (fun i => spec (ledger i) (amount i) (balance i) (approved i) (mode i))
    privateData R

/-- Concrete code for the same contract, with a direct and a staged
provider. It reads the pointer in the selected credit branch. -/
def terminal (κ : Fin 5 → Loc) : Cmd Loc :=
  let s := Value.loc (κ 0)
  let p := Value.loc (κ 1)
  let a := Value.loc (κ 2)
  let q := Value.loc (κ 3)
  let d := Value.loc (κ 4)
  forward s p q d [cmd| *p := alloc(*a)] [cmd| *p := *a ;; *p := alloc(*p)]

theorem route_direct_staged :
    Source (terminal (Loc := Loc)) ∧ ∀ (κ : Fin 5 → Loc) r n k b m,
      Triple (Upper (Atom (account κ r n k b m))) (terminal κ)
        (Atom (account κ r n (k+n) b m)) := by
  refine ⟨forward_source direct_source staged_source,?_⟩
  intro κ r n k b m
  apply forward_spec
  · exact .alloc (.val _) (.load (.val _))
  · exact .seq (.store (.val _) (.load (.val _))) (.alloc (.val _) (.load (.val _)))
  · cases m
    · exact staged _ _ _
    · exact direct _ _ _

end
end CSL.Cmd.Settlement
