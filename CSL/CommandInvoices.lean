import CSL.CommandFootprint
import CSL.CommandSource
import CSL.CommandControl
import CSL.CommandReplacement

/-! Each invoice is a distinct owned cell, with its own amount.
A payment library consumes a cell and may either credit it or discard
it. The caller wants *every* possible final balance. -/
namespace CSL.Cmd.Invoices
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {lib : (Fin 2 → Loc) → Cmd Loc}

/-- The two ports name the current invoice and the caller's ledger.
There is no variable for an outcome or for an approval decision. -/
def Contract (lib : (Fin 2 → Loc) → Cmd Loc) : Prop :=
  ∀ θ (v k : Int),
    let a := Value.loc (θ 0)
    let r := Value.loc (θ 1)
    Triple (Upper (Atom (hsep (pt a (.int v)) (pt r (.int k))))) (lib θ)
      (Plus (Upper (Atom (pt r (.int (k+v))))) (Upper (Atom (pt r (.int k)))))

/-- A static sequence of calls. Only the wiring is given at link
time. The amounts are read from the heap by the chosen library. -/
def settleAll (lib : (Fin 2 → Loc) → Cmd Loc) (r : Loc) : List Loc → Cmd Loc
  | [] => Cmd.skip
  | a :: xs => lib (fun i => if i = 0 then a else r) ;; settleAll lib r xs

theorem source {n : Nat} (src : Source lib) (r : Fin n) (items : List (Fin n)) :
    Source (fun ι : Fin n → Loc => settleAll lib (ι r) (items.map ι)) := by
  induction items with
  | nil => exact .skip
  | cons a xs ih =>
    let w : Fin 2 → Fin n := fun i => if i = 0 then a else r
    have eq (ι : Fin n → Loc) : (fun i : Fin 2 => if i = 0 then ι a else ι r) = ι ∘ w := by
      funext i
      by_cases t : i = 0 <;> simp [w,t]
    simp only [List.map_cons,settleAll,eq]
    exact .seq (src.reindex w) ih

def bills : List (Loc × Int) → HProp Loc
  | [] => emp
  | (a,v) :: xs => hsep (pt (.loc a) (.int v)) (bills xs)

/-- All subsequences, including the empty one. Equal amounts can
occur at different positions. The final heap contains just the ledger. -/
def balances (r : Loc) (k : Int) (amounts : List Int) : HProp Loc := fun h =>
  ∃ paid : List Int, paid.Sublist amounts ∧ pt (.loc r) (.int (k + paid.sum)) h

theorem balances_cons (r : Loc) (k v : Int) (xs : List Int) :
    balances r k (v::xs) = fun h => balances r (k+v) xs h ∨ balances r k xs h := by
  funext h
  apply propext
  constructor
  · rintro ⟨p,b,i⟩
    rcases List.sublist_cons_iff.mp b with t|⟨l,rfl,t⟩
    · exact .inr ⟨p,t,i⟩
    · exact .inl ⟨l,t,by simpa [Int.add_assoc] using i⟩
  · rintro (⟨p,b,i⟩|⟨p,b,i⟩)
    · exact ⟨v::p,b.cons_cons v,by simpa [Int.add_assoc] using i⟩
    · exact ⟨p,b.cons v,i⟩

private theorem merge (r : Loc) (v k : Int) (xs : List Int) :
    Plus (Atom (balances r (k+v) xs)) (Atom (balances r k xs)) ⊢ᶜ
      Atom (balances r k (v::xs)) := by
  intro u m
  obtain ⟨_,_,rfl,yes,no⟩ := plus_iff.mp m
  rw [balances_cons]
  exact fun h => or_congr (yes h) (no h)

/-- Ordinary framing suffices. Distribute the unprocessed records into
the two contributions, then use the continuation on each whole group. -/
theorem all_balances (src : Source lib) (spec : Contract lib)
    (r : Loc) (xs : List (Loc × Int)) (k : Int) :
    Triple (Upper (Atom (hsep (pt (.loc r) (.int k)) (bills xs))))
      (settleAll lib r (xs.map Prod.fst))
      (Atom (balances r k (xs.map Prod.snd))) := by
  induction xs generalizing k with
  | nil =>
    simp only [bills,hsep_emp,List.map_nil,settleAll]
    apply (skip_spec _).weaken
    intro u m
    simpa [balances,Atom] using upper_unique (pt_unique (.loc r) (.int k)) m
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    let θ : Fin 2 → Loc := fun i => if i = 0 then a else r
    have first := frame (spec θ v k) (src.program θ) (bills xs)
    simp only [resource_plus,resource_upper_atom,θ,show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte,hsep_assoc,hsep_swap (pt (.loc a) _) (pt (.loc r) _)] at first
    simp only [bills,List.map_cons,settleAll]
    exact first.bind (((ih (k+v)).plus (ih k)).weaken (merge r v k _))

/-- One ledger entry followed by exactly n entries for the n invoices.
The same code handles every assignment of amounts to these cells. -/
theorem installed (n : Nat) (src : Source lib) (spec : Contract lib) :
    let batch := fun ι : Fin (n+1) → Loc =>
      settleAll lib (ι 0) (List.ofFn fun i : Fin n => ι i.succ)
    Source batch ∧ ∀ ι (v : Fin n → Int) k R,
      let xs := List.ofFn fun i => (ι i.succ, v i)
      Triple (Sep (Upper (Atom (hsep (pt (.loc (ι 0)) (.int k)) (bills xs)))) R)
        (batch ι) (Sep (Atom (balances (ι 0) k (List.ofFn v))) R) := by
  intro batch
  have built : Source batch := by
    simpa only [List.map_ofFn,Function.comp_def] using source src (0 : Fin (n+1))
      (List.ofFn fun i : Fin n => i.succ)
  refine ⟨built,?_⟩
  intro ι v k R xs
  have full := all_balances src spec (ι 0) xs k
  simp only [xs,List.map_ofFn,Function.comp_def] at full
  exact independent full (built.program ι) (tight_atom _) R

end
end CSL.Cmd.Invoices
