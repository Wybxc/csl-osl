import CSL.CommandLedger

/-! Start with the same two balances. A choice installs a provider and
an account pointer together. A single shared command must preserve this
correlation, including the untouched balance, on both nonempty paths. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {run : Cmd Loc}
  (κ : Fin 5 → Loc) (x y : Loc) (n k l : Int)

def twoLedgers (κ : Fin 5 → Loc) (x y : Loc) (n k l : Int) : HProp Loc :=
  hsep (pt (.loc (κ 4)) .unit) (hsep (pt (.loc (κ 0)) .unit)
    (hsep (request (.loc (κ 1)) (.loc (κ 2)) n)
      (hsep (pt (.loc (κ 3)) (.bool true))
        (hsep (pt (.loc x) (.int k)) (pt (.loc y) (.int l))))))

def chooseLedger (κ : Fin 5 → Loc) (x y : Loc) (run : Cmd Loc) : Cmd Loc :=
  let s := Value.loc (κ 0)
  let p := Value.loc (κ 4)
  let a := Value.loc x
  let b := Value.loc y
  [cmd| choose((*p := a ;; *s := #true), (*p := b ;; *s := #false)) ;; {run}]

theorem chooseLedger_source {m : Nat} {run : (Fin 5 → Loc) → Cmd Loc}
    (src : Source run) (w : Fin 5 → Fin m) (i j : Fin m) :
    Source (fun ι : Fin m → Loc =>
      chooseLedger (ι ∘ w) (ι i) (ι j) (run (ι ∘ w))) := by
  have routed := src.reindex w
  unfold chooseLedger
  cmd_source

private theorem select_account (m : Bool) :
    let s := Value.loc (κ 0)
    let p := Value.loc (κ 4)
    Triple (Atom (twoLedgers κ x y n k l))
      [cmd| *p := #(Value.loc x) ;; *s := #(Value.bool m)]
      (Atom (hsep (account κ x n k true m) (pt (.loc y) (.int l)))) := by
  intro s p
  simp only [twoLedgers,account,order,decision,↓reduceIte,hsep_assoc]
  refine (assign _ p .unit (.loc x) (e := val (.loc x)) (by intros; rfl)).bind ?_
  rw [hsep_swap,hsep_swap (pt _ (.loc x)) (pt _ (.bool m))]
  exact assign _ s .unit (.bool m) (by intros; rfl)

private theorem post_selected (m : Bool) (prog : Program run)
    (localSpec : Triple (Upper (Atom (account κ x n k true m))) run
      (Atom (account κ x n (k+n) true m))) :
    Triple (Atom (hsep (account κ x n k true m) (pt (.loc y) (.int l)))) run
      (Atom (hsep (account κ x n (k+n) true m) (pt (.loc y) (.int l)))) := by
  have upper := localSpec.weaken (Q' := Upper (Atom (account κ x n (k+n) true m)))
    (fun u t => ⟨u,Group.incl_refl u,t⟩)
  have extra := frame upper prog (pt (.loc y) (.int l))
  rw [resource_upper_atom,resource_upper_atom] at extra
  apply extra.consequence (fun u t => ⟨u,Group.incl_refl u,t⟩)
  rw [hsep_comm]
  exact upper_unique (cell_unique _ _ (cell_unique _ _ (order_single _ _ _ _ _ _ _ _ _)))

/-- Both routes occur. There are no mixed answers pairing one
provider with the other destination or updating both balances. -/
theorem chooseLedger_spec (prog : Program run)
    (spec : ∀ r i j b m, Triple (Upper (Atom (account κ r i j b m))) run
      (Atom (account κ r i (j+i) b m))) :
    Triple (Atom (twoLedgers κ x y n k l)) (chooseLedger κ x y run)
      (Plus (Atom (hsep (account κ x n (k+n) true true) (pt (.loc y) (.int l))))
        (Atom (hsep (account κ y n (l+n) true false) (pt (.loc x) (.int k))))) := by
  have first := select_account κ x y n k l true
  have second := select_account κ y x n l k false
  have swap : twoLedgers κ y x n l k = twoLedgers κ x y n k l := by
    unfold twoLedgers
    rw [hsep_comm (pt (.loc y) _)]
  rw [swap] at second
  exact (first.either second).bind
    ((post_selected κ x y n k l true prog (spec x n k true true)).plus
      (post_selected κ y x n l k false prog (spec y n l true false)))

private theorem prepend {p : Loc} {w : Value Loc} {h : Heap Loc} {G : HProp Loc}
    (fresh : h.get p = none) (rest : G h) :
    hsep (pt (.loc p) w) G (h.put p (some w)) := (cell_split p).mpr ⟨_,fresh,rest,rfl⟩

/-- The joint specification actually has an input, for every amount
and both balances, at any wiring with seven different cells. -/
theorem twoLedgers_live (distinct : [κ 4,κ 0,κ 1,κ 2,κ 3,x,y].Nodup) :
    ∃ u, Atom (twoLedgers κ x y n k l) u := by
  suffices ∃ h, twoLedgers κ x y n k l h from ⟨⟨_,this⟩,fun _ => Iff.rfl⟩
  simp only [twoLedgers,request,hsep_assoc]
  have last : pt (.loc y) (.int l) (Heap.cell y (.int l)) := ⟨_,rfl,rfl⟩
  refine ⟨_,prepend ?_ (prepend ?_ (prepend ?_ (prepend ?_ (prepend ?_ (prepend ?_ last)))))⟩
  all_goals
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or,List.nodup_nil,and_true] at distinct
    simp_all [Heap.cell,Heap.put]

/-- The concrete pair of providers, the two correlated routes and
an arbitrary independent frame in one closed construction. -/
theorem installed {m : Nat} (w : Fin 5 → Fin m) (i j : Fin m) :
    let client := fun ι : Fin m → Loc =>
      chooseLedger (ι ∘ w) (ι i) (ι j) (terminal (ι ∘ w))
    Source client ∧
      ∀ (ι : Fin m → Loc) n k l R,
      let κ := ι ∘ w
      let x := ι i
      let y := ι j
      Triple (Sep (Atom (twoLedgers κ x y n k l)) R) (client ι)
        (Sep (Plus (Atom (hsep (account κ x n (k+n) true true) (pt (.loc y) (.int l))))
          (Atom (hsep (account κ y n (l+n) true false) (pt (.loc x) (.int k))))) R) := by
  intro client
  obtain ⟨src,contracts⟩ := route_direct_staged (Loc := Loc)
  have linked := chooseLedger_source src w i j
  refine ⟨linked,?_⟩
  intro ι n k l R κ x y
  exact independent (chooseLedger_spec κ x y n k l (src.program κ) (contracts κ))
    (linked.program ι) tight_plus R

end
end CSL.Cmd.Settlement
