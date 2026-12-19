import CSL.CommandPollExpanded
import CSL.CommandInvoicePorts

/-! An arbitrary list of invoices shares the same two descriptor
cells. Temporary addresses may be reused across calls. -/
namespace CSL.Cmd.Poll
noncomputable section
open Invoices
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}
  {lib : (Fin 4 → Loc) → Cmd Loc} {start T L : Nat}

def batch (lib : (Fin 4 → Loc) → Cmd Loc) (q d r : Loc) (items : List Loc) : Cmd Loc :=
  settleAll (fun θ => lib (wire q d (θ 0) (θ 1))) r items

theorem batch_source (src : Source lib) (q d r : Fin n) (items : List (Fin n)) :
    Source (fun ι : Fin n → Loc => batch lib (ι q) (ι d) (ι r) (items.map ι)) := by
  induction items with
  | nil => exact .skip
  | cons a xs ih =>
    have changePorts (ι : Fin n → Loc) :
        wire (ι q) (ι d) (ι a) (ι r) = ι ∘ wire q d a r := by
      funext i
      simp only [Function.comp_apply,wire]
      split <;> first | rfl | split <;> first | rfl | split <;> rfl
    have head : Source (fun ι : Fin n → Loc => lib (wire (ι q) (ι d) (ι a) (ι r))) := by
      simp only [changePorts]
      exact src.reindex _
    exact head.seq ih

/-- The answer and counter are returned exactly at their initial
values. Every sublist sum occurs, including zero when no invoice
is accepted. -/
theorem batch_spec (lt : start < L) (le : L ≤ T) :
    ∀ (q d r : Loc) (xs : List (Loc × Int)) (k : Int),
      let slots := record (.loc q) (.loc d) 0 .unit
      Triple (Upper (Atom (hsep slots (hsep (pt (.loc r) (.int k)) (bills xs)))))
        (batch (managed start T L) q d r (xs.map Prod.fst))
        (Atom (hsep slots (balances r k (xs.map Prod.snd)))) := by
  let run := managed (Loc := Loc) start T L
  have src := managed_source (Loc := Loc) start T L
  have rule := managed_spec (Loc := Loc) lt le
  intro q d r xs k slots
  let service := fun θ : Fin 2 → Loc => run (wire q d (θ 0) (θ 1))
  have prog (θ) : Program (service θ) := src.program _
  have calls (θ : Fin 2 → Loc) (v k : Int) :
      let a := Value.loc (θ 0)
      let r := Value.loc (θ 1)
      Triple (Resource slots (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))))
        (service θ)
        (Resource slots (Plus (Upper (Atom (pt r (.int (k+v))))) (Upper (Atom (pt r (.int k)))))) := by
    intro a r
    rw [resource_upper_atom,resource_plus,resource_upper_atom,resource_upper_atom,
      hsep_comm _ slots,hsep_comm _ slots,hsep_comm _ slots]
    apply (rule (wire q d (θ 0) (θ 1)) v k).weaken
    intro u m
    obtain ⟨x,y,rfl,p,t⟩ := plus_iff.mp m
    exact plus_iff.mpr ⟨x,y,rfl,⟨x,Group.incl_refl _,p⟩,⟨y,Group.incl_refl _,t⟩⟩
  have all := all_balances_with slots prog calls r xs k
  rw [resource_upper_atom,hsep_comm _ slots] at all
  exact all.weaken (resource_exact (cell_unique _ _ (pt_unique _ _)))

/-- A single legal source for all amounts and policies with a
separate independent caller group. There are two extra entries
regardless of the number of invoices. -/
theorem batch_installed (n : Nat) (lt : start < L) (le : L ≤ T) :
    let client := fun ι : Fin (n+3) → Loc =>
      batch (managed start T L) (ι 0) (ι 1) (ι 2) (List.ofFn fun i : Fin n => ι i.succ.succ.succ)
    Source client ∧
    ∀ (ι : Fin (n+3) → Loc) (v : Fin n → Int) (k : Int) (R : HCtx Loc),
      let slots := record (.loc (ι 0)) (.loc (ι 1)) 0 .unit
      let xs := List.ofFn fun i => (ι i.succ.succ.succ, v i)
      Triple (Sep (Upper (Atom (hsep slots (hsep (pt (.loc (ι 2)) (.int k)) (bills xs))))) R)
        (client ι) (Sep (Atom (hsep slots (balances (ι 2) k (List.ofFn v)))) R) := by
  intro client
  have src := managed_source (Loc := Loc) start T L
  have rule := batch_spec (Loc := Loc) lt le
  have source : Source client := by
    simpa only [List.map_ofFn,Function.comp_def] using batch_source src (0 : Fin (n+3)) 1 2
      (List.ofFn fun i : Fin n => i.succ.succ.succ)
  refine ⟨source,?_⟩
  intro ι v k R slots xs
  have main := rule (ι 0) (ι 1) (ι 2) xs k
  simp only [xs,List.map_ofFn,Function.comp_def] at main
  exact independent main (source.program ι) (tight_atom _) R


theorem batch_live_iff (q d r : Loc) (xs : List (Loc × Int)) (k : Int) :
    (∃ h, hsep (record (.loc q) (.loc d) 0 .unit) (hsep (pt (.loc r) (.int k)) (bills xs)) h)
      ↔ (q :: d :: r :: xs.map Prod.fst).Nodup := by
  have live := Invoices.live_iff q ((d,0)::(r,k)::xs) 0
  simp only [bills,List.map_cons] at live
  rw [← live,record,hsep_assoc]
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨g,u,e,_⟩ := (cell_split q).mp m
    exact ⟨_,cell_intro u e⟩
  · rintro ⟨h,m⟩
    obtain ⟨g,u,e,_⟩ := (cell_split q).mp m
    exact ⟨_,cell_intro u e⟩

/-- A two-port invoice library can replace all retries and allocations
when the client observes only the restored slots and final ledger.
The suffix may query the allocation policy again. -/
theorem replace_batch {P Q : HCtx Loc} {plain : (Fin 2 → Loc) → Cmd Loc}
    (src : Source plain) (service : Contract plain) (lt : start < L) (le : L ≤ T)
    (ι : Fin n → Loc) (q d r : Fin n) (items : List (Fin n)) (suffix : Cmd Loc) :
    let slots := record (.loc (ι q)) (.loc (ι d)) 0 .unit
    (P ⊢ᶜ Upper (Atom (fun h => ∃ (k : Int) (v : Fin n → Int),
      hsep (hsep slots (hsep (pt (.loc (ι r)) (.int k))
        (bills (items.map (fun i => (ι i,v i)))))) (fun _ => True) h))) →
    (Triple P (batch (managed start T L) (ι q) (ι d) (ι r) (items.map ι) ;; suffix) Q ↔
      Triple P (settleAll plain (ι r) (items.map ι) ;; suffix) Q) := by
  intro slots inputs
  have code := (Invoices.source src r items).program ι
  apply replace_local (I := Int × (Fin n → Int))
    (A := fun (k,v) => hsep slots (hsep (pt (.loc (ι r)) (.int k))
      (bills (items.map (fun i => (ι i,v i))))))
    (B := fun (k,v) => hsep slots (balances (ι r) k (items.map v)))
    ((batch_source (managed_source start T L) q d r items).program ι) code
  · rintro ⟨k,v⟩
    simpa only [List.map_map,Function.comp_def] using
      batch_spec lt le (ι q) (ι d) (ι r) (items.map (fun i => (ι i,v i))) k
  · rintro ⟨k,v⟩
    have direct := all_balances src service (ι r) (items.map (fun i => (ι i,v i))) k
    simp only [List.map_map,Function.comp_def] at direct
    have framed := frame direct code slots
    rw [resource_upper_atom,hsep_comm _ slots] at framed
    exact framed.weaken (resource_exact (cell_unique _ _ (pt_unique _ _)))
  · simpa only [Prod.exists] using inputs

end
end CSL.Cmd.Poll
