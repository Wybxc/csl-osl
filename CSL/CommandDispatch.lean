import CSL.CommandSettlementReplace

/-! Read a deployment switch on each invocation. The two providers are
ordinary, statically linked commands. The code following the choice
of provider is shared. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c d : Cmd Loc}

/-- Move a shared suffix under a branch, testing the *old* heap just
once. In particular, a faulty guard is not hidden by the suffix. -/
theorem branch_seq (e : Expr Loc) (c d k : Cmd Loc) :
    (branch e c d ;; k) = branch e (c ;; k) (d ;; k) := by
  funext h a z
  rw [seq,extend_apply,Outcome.bind_mem]
  cases u : e h with
  | none => simp [branch,u]
  | some v =>
    cases v with
    | bool b => cases b <;> simp only [seq,branch,u,extend_apply,Outcome.bind_mem]
    | _ => simp [branch,u]

/-- Only the selected command needs a contract. The switch belongs to
the caller. Reading it does not consume the frame. -/
theorem branch_owned {e : Expr Loc} {F : HProp Loc} {P Q : HCtx Loc}
    (b : Bool) (test : ReadOnly e) (known : ∀ f, F f → e f = some (.bool b))
    (prog : Program (cond b c d)) (t : Triple P (cond b c d) Q) :
    Triple (Resource F P) (branch e c d) (Resource F Q) := by
  have guard : Resource F P ⊢ᶜ Upper (Atom (fun h => e h = some (.bool b))) := by
    rintro _ ⟨_,_,parts,_⟩
    apply upper_atom.mpr
    intro h m
    obtain ⟨x,f,sep,rfl,_,w⟩ := parts h m
    rw [Heap.join_comm sep]
    exact test.frame sep.symm (known f w)
  have result := frame t prog F
  cases b
  · exact branch_no guard result
  · exact branch_yes guard result

namespace Settlement
variable (s p a q r : Value Loc) (n k : Int) (approved mode : Bool)

/-- The switch and the request are real cells. A declined request
does not need a ledger. -/
def order (s p a q r : Value Loc) (n k : Int) (approved mode : Bool) : HProp Loc :=
  hsep (pt s (.bool mode)) (hsep (request p a n) (decision q r k approved))

/-- Select a provider before running the common credit and cleanup. -/
def postVia (s p q r : Value Loc) (c d : Cmd Loc) : Cmd Loc :=
  settle p q r [cmd| if: *s then {c} else {d}]

theorem order_single :
    ∀ ⦃h g⦄, order s p a q r n k approved mode h →
      order s p a q r n k approved mode g → h = g := by
  unfold order request decision
  rw [hsep_assoc]
  apply cell_unique
  apply cell_unique
  apply cell_unique
  cases approved
  · simpa only [Bool.false_eq_true,↓reduceIte,hsep_emp] using pt_unique q (.bool false)
  · exact cell_unique _ _ (pt_unique _ _)

theorem order_unique :
    Upper (Atom (order s p a q r n k approved mode)) ⊢ᶜ
      Atom (order s p a q r n k approved mode) :=
  upper_unique (order_single s p a q r n k approved mode)

theorem postVia_spec
    (prog : Program (cond mode c d))
    (provider : Triple (Atom (request p a n)) (cond mode c d)
      (Upper (Atom (ticket p a n)))) :
    Triple (Upper (Atom (order s p a q r n k approved mode)))
      (postVia s p q r c d) (Atom (order s p a q r n (k+n) approved mode)) := by
  have one := per_request p a q r n k approved provider prog
  have guard (f) (t : pt s (.bool mode) f) : load (val s) f = some (.bool mode) :=
    load_cell (F := emp) (by rwa [hsep_emp])
  have selected : Triple (Upper (Atom (hsep (request p a n) (decision q r k approved))))
      (cond mode (settle p q r c) (settle p q r d))
      (Upper (Atom (hsep (request p a n) (decision q r (k+n) approved)))) := by
    cases mode <;> exact one.weaken (fun u m => ⟨u,Group.incl_refl u,m⟩)
  have made : Program (cond mode (settle p q r c) (settle p q r d)) := by
    cases mode <;> exact settle_program _ _ _ prog
  have both := branch_owned mode (.load (.val s)) guard made selected
  rw [resource_upper_atom,resource_upper_atom,hsep_comm _ (pt s _),hsep_comm _ (pt s _)] at both
  apply Triple.weaken _ (order_unique s p a q r n (k+n) approved mode)
  unfold postVia settle
  rw [branch_seq,branch_seq]
  exact both

/-- A void is sent through the other provider. Restore the request
amount afterwards, leaving the deployment switch in its new state. -/
def postAndVoid (s p a q r : Value Loc) (c d : Cmd Loc) : Cmd Loc := [cmd|
  {postVia s p q r c d} ;;
  *s := (*s == #false) ;;
  *a := 0 - *a ;;
  {postVia s p q r c d} ;;
  *a := 0 - *a]

private theorem switch :
    Triple (Atom (order s p a q r n k approved mode)) [cmd| *s := (*s == #false)]
      (Atom (order s p a q r n k approved (!mode))) := by
  apply assign
  intro h m
  cases mode <;> simp [equal,load_cell m,val]

private theorem negate :
    Triple (Atom (order s p a q r n k approved mode)) [cmd| *a := 0 - *a]
      (Atom (order s p a q r (-n) k approved mode)) := by
  simp only [order,request,hsep_assoc,hsep_swap (pt p _) (pt a _),
    hsep_swap (pt s _) (pt a _)]
  apply assign
  intro h m
  simp [sub,arith,load_cell m,val]

theorem postAndVoid_spec
    (prog : ∀ b, Program (cond b c d))
    (providers : ∀ b i, Triple (Atom (request p a i)) (cond b c d)
      (Upper (Atom (ticket p a i)))) :
    Triple (Upper (Atom (order s p a q r n k approved mode)))
      (postAndVoid s p a q r c d) (Atom (order s p a q r n k approved (!mode))) := by
  have first := postVia_spec s p a q r n k approved mode (prog mode) (providers mode n)
  have second := postVia_spec s p a q r (-n) (k+n) approved (!mode)
    (prog (!mode)) (providers (!mode) (-n))
  rw [show k + n + -n = k by omega] at second
  have restore := negate s p a q r (-n) k approved (!mode)
  rw [Int.neg_neg] at restore
  exact first.bind ((switch s p a q r n (k+n) approved mode).bind
    ((negate s p a q r n (k+n) approved (!mode)).bind
      ((second.strengthen (fun u m => ⟨u,Group.incl_refl u,m⟩)).bind restore)))

/-- The call sites see only their two ports. The enclosing command
knows the switch, handle, amount, approval and ledger, in that order. -/
theorem postVia_source {c d : (Fin 2 → Loc) → Cmd Loc}
    (left : Source c) (right : Source d) :
    Source (fun κ : Fin 5 → Loc =>
      let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
      postVia (.loc (κ 0)) (.loc (κ 1)) (.loc (κ 3)) (.loc (κ 4))
        (c (κ ∘ w)) (d (κ ∘ w))) := by
  let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
  have live := left.reindex w
  have fallback := right.reindex w
  unfold postVia settle
  cmd_source

theorem postAndVoid_source {c d : (Fin 2 → Loc) → Cmd Loc}
    (left : Source c) (right : Source d) :
    Source (fun κ : Fin 5 → Loc =>
      let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
      postAndVoid (.loc (κ 0)) (.loc (κ 1)) (.loc (κ 2)) (.loc (κ 3)) (.loc (κ 4))
        (c (κ ∘ w)) (d (κ ∘ w))) := by
  have linked := postVia_source left right
  unfold postAndVoid
  cmd_source

theorem postAndVoid_program (pc : Program c) (pd : Program d) :
    Program (postAndVoid s p a q r c d) := by
  have send := settle_program p q r (Program.branch (.load (.val s)) pc pd)
  have charge : Program [cmd| *a := 0 - *a] := .store (.val _) (.sub (.val _) (.load (.val _)))
  exact .seq send (.seq (.store (.val _) (.equal (.load (.val _)) (.val _)))
    (.seq charge (.seq send charge)))

/-- No assumptions on the final continuation. It can allocate and
compare addresses again using the very same policy. -/
theorem void_before {P Q : HCtx Loc}
    (prog : ∀ b, Program (cond b c d))
    (providers : ∀ b i, Triple (Atom (request p a i)) (cond b c d)
      (Upper (Atom (ticket p a i))))
    (own : P ⊢ᶜ Upper (Atom (fun h => ∃ n k b m,
      hsep (order s p a q r n k b m) (fun _ => True) h))) (suffix : Cmd Loc) :
    Triple P (postAndVoid s p a q r c d ;; suffix) Q ↔
      Triple P ([cmd| *s := (*s == #false)] ;; suffix) Q := by
  apply replace_local
    (A := fun (n,k,b,m) => order s p a q r n k b m)
    (B := fun (n,k,b,m) => order s p a q r n k b (!m))
    (postAndVoid_program s p a q r (prog true) (prog false))
    (.store (.val _) (.equal (.load (.val _)) (.val _)))
  · rintro ⟨i,j,b,m⟩
    exact postAndVoid_spec s p a q r i j b m prog providers
  · rintro ⟨i,j,b,m⟩
    exact (switch s p a q r i j b m).strengthen (order_unique s p a q r i j b m)
  · simpa only [Prod.exists] using own

/-- An absent or non-Boolean switch fails before either library runs. -/
theorem bad_switch {h : Heap Loc} (invalid : ∀ b, load (val s) h ≠ some (.bool b))
    (c d : Cmd Loc) (α : Allocator Loc) (z) :
    postVia s p q r c d h α z ↔ z = none := by
  unfold postVia settle
  rw [branch_seq,branch_seq]
  exact branch_fault invalid _ _ _ _

end Settlement
end
end CSL.Cmd
