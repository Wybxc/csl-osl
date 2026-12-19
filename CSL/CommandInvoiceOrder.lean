import CSL.CommandInvoices

/-! Reorder the calls, replace their library and keep an arbitrary
suffix. Private caller records may be correlated with the amounts.
In particular, a later allocation still uses the original policy. -/
namespace CSL.Cmd.Invoices
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}
  {c d : (Fin 2 → Loc) → Cmd Loc} {P Q : HCtx Loc}

private theorem bills_perm {xs ys : List (Loc × Int)} (p : xs.Perm ys) :
    bills xs = bills ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => cases x; simp only [bills,ih]
  | swap x y _ => cases x; cases y; simp only [bills]; exact hsep_swap ..
  | trans _ _ l r => exact l.trans r

private theorem balances_perm (r : Loc) (k : Int) {xs ys : List Int} (p : xs.Perm ys) :
    balances r k xs = balances r k ys := by
  induction p generalizing k with
  | nil => rfl
  | cons v _ ih => simp only [balances_cons,ih]
  | swap v w _ =>
    simp only [balances_cons,show k+w+v = k+v+w by omega]
    funext h
    apply propext
    simp only [or_assoc,or_left_comm,or_comm]
  | trans _ _ l t => exact (l k).trans (t k)

theorem reorder (left : Source c) (lc : Contract c) (right : Source d) (rc : Contract d)
    (ι : Fin n → Loc) (r : Fin n) {xs ys : List (Fin n)} (order : xs.Perm ys)
    (cover : P ⊢ᶜ Upper (Atom (fun h => ∃ (k : Int) (v : Fin n → Int),
      hsep (hsep (pt (.loc (ι r)) (.int k)) (bills (xs.map (fun i => (ι i, v i)))))
        (fun _ => True) h))) (suffix : Cmd Loc) :
    Triple P (settleAll c (ι r) (xs.map ι) ;; suffix) Q ↔
    Triple P (settleAll d (ι r) (ys.map ι) ;; suffix) Q := by
  apply replace_local (I := Int × (Fin n → Int))
    (A := fun (k,v) =>
      hsep (pt (.loc (ι r)) (.int k)) (bills (xs.map (fun i => (ι i, v i)))))
    (B := fun (k,v) => balances (ι r) k (xs.map v))
    ((source left r xs).program ι) ((source right r ys).program ι)
  · rintro ⟨k,v⟩
    simpa only [List.map_map,Function.comp_def] using
      all_balances left lc (ι r) (xs.map (fun i => (ι i, v i))) k
  · rintro ⟨k,v⟩
    simpa only [List.map_map,Function.comp_def,bills_perm (order.map (fun i => (ι i, v i))),
      balances_perm (ι r) k (order.map v)] using
      all_balances right rc (ι r) (ys.map (fun i => (ι i, v i))) k
  · simpa only [Prod.exists] using cover

end
end CSL.Cmd.Invoices
