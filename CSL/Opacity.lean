import CSL.Renaming
import CSL.Witness
import CSL.HeapSyntax

/-! Consequences of construction. The following tests quantify over all
address types and all implementations of a proposed contract, including
ones that try to route a location through a pair or a branch. -/
namespace CSL.HeapLang
noncomputable section
open Classical

variable {Loc : Type}

/-- A transposition requires no numeric structure on locations. -/
def swap (p q : Loc) : Renaming Loc where
  loc x := if x = p then q else if x = q then p else x
  loc_loc x := by
    by_cases a : x = p
    · subst x; by_cases e : q = p <;> simp [e]
    by_cases b : x = q
    · subst x; simp [a]
    simp [a,b]

@[simp] theorem swap_left (p q : Loc) : (swap p q).loc p = q := by simp [swap]

variable [InfiniteLoc Loc] {c : Comp Loc}

/-- If an implementation with fixed data input on the empty heap specifies
which replies occur for each singleton first offer, these sets must be
transported by swaps. It may allocate again, branch, or run a loop. -/
theorem first_offer (x : Value Loc) (fixed : ∀ s : Renaming Loc, s.act x = x)
    (h : ∀ s : Renaming Loc, s.Related c c)
    (replies : Loc → Value Loc → Prop)
    (spec : ∀ a : Allocator Loc, ∀ p, (∀ r, a.offers .emp r ↔ r = p) →
      ∀ v, c (x,.emp) a (some (v,.emp)) ↔ replies p v)
    (p q : Loc) (v : Value Loc) : replies p v ↔ replies q ((swap p q).act v) := by
  let a := prefer (fun _ => p)
  let s := swap p q
  have u (r) : a.offers .emp r ↔ r = p := prefer_free rfl _
  have w (r) : (s.policy a).offers .emp r ↔ r = q := by
    change a.offers (s.heap .emp) (s.loc r) ↔ _
    rw [s.emp,u]
    have t : s.loc p = q := swap_left _ _
    exact ⟨fun e => (s.loc_loc r).symm.trans ((congrArg s.loc e).trans t),
      fun e => (congrArg s.loc (e.trans t.symm)).trans (s.loc_loc p)⟩
  rw [← spec a p u,← spec _ q w]
  simpa only [Renaming.onRow,fixed,Renaming.emp,Option.map_some] using
    h s (x,.emp) a (some (v,.emp))

/-- In particular no first offer can be converted into a nonconstant
number. The same proof works for parity as a Boolean observation. -/
theorem no_number (x : Value Loc) (fixed : ∀ s : Renaming Loc, s.act x = x)
    (h : ∀ s : Renaming Loc, s.Related c c) (n : Loc → Int)
    (spec : ∀ a : Allocator Loc, ∀ p, (∀ r, a.offers .emp r ↔ r = p) →
      ∀ v, c (x,.emp) a (some (v,.emp)) ↔ v = .int (n p)) (p q : Loc) :
    n p = n q :=
  Value.int.inj ((first_offer x fixed h (fun x v => v = .int (n x)) spec p q (.int (n p))).mp rfl)

theorem no_bit (x : Value Loc) (fixed : ∀ s : Renaming Loc, s.act x = x)
    (h : ∀ s : Renaming Loc, s.Related c c) (b : Loc → Bool)
    (spec : ∀ a : Allocator Loc, ∀ p, (∀ r, a.offers .emp r ↔ r = p) →
      ∀ v, c (x,.emp) a (some (v,.emp)) ↔ v = .bool (b p)) (p q : Loc) :
    b p = b q :=
  Value.bool.inj ((first_offer x fixed h (fun x v => v = .bool (b x)) spec p q (.bool (b p))).mp rfl)

/-- Both decisions may be reachable. Hiding the number in a pair gives
no additional power to distinguish locations. -/
theorem no_receipt_number (x : Value Loc) (fixed : ∀ s : Renaming Loc, s.act x = x)
    (h : ∀ s : Renaming Loc, s.Related c c) (n : Loc → Int)
    (spec : ∀ a : Allocator Loc, ∀ p, (∀ r, a.offers .emp r ↔ r = p) →
      ∀ v, c (x,.emp) a (some (v,.emp)) ↔ ∃ b, v = .pair (.int (n p)) (.bool b))
    (p q : Loc) : n p = n q := by
  obtain ⟨_,e⟩ := (first_offer x fixed h (fun x v => ∃ b, v = .pair (.int (n x)) (.bool b))
    spec p q (.pair (.int (n p)) (.bool true))).mp ⟨true,rfl⟩
  exact Value.int.inj (Value.pair.inj e).1

/-- A captured raw host function could inspect a runtime argument without
allocating at all. No public binder can implement such a test. -/
theorem input_number (k : Var → Expr Loc) (n : Loc → Int)
    (spec : ∀ p (a : Allocator Loc) v,
      fromInput k (.loc p,.emp) a (some (v,.emp)) ↔ v = .int (n p)) (p q : Loc) :
    n p = n q := by
  have u := (fromInput_rename k (swap p q) (.loc p,.emp) .allFree
    (some (.int (n p),.emp))).mp ((spec p _ _).mpr rfl)
  simp only [Renaming.onRow,Renaming.act,Renaming.emp,swap_left,Option.map_some] at u
  exact Value.int.inj ((spec q _ _).mp u)

end
end CSL.HeapLang
