import CSL.CommandRenaming
import CSL.CommandRules
import CSL.Reflection

/-! Negative tests for the source boundary. The unrestricted command
generator is intentionally used below to exhibit an inadmissible family.
The examples are parametric in the address type. -/
namespace CSL.Cmd
noncomputable section
open Classical
open CSL.HeapLang (Renaming swap swap_left)
variable {Loc : Type} [InfiniteLoc Loc]

/-- Even for a single advertised port, a common construction cannot
classify every fresh-for-the-port identity by a nonconstant number.
The implementation can use all the control and allocation operations. -/
theorem Source.no_table {c : (Fin 1 → Loc) → Cmd Loc} (hc : Source c) (key : Loc → Int)
    (spec : ∀ p q, p ≠ q → ∀ a z,
      c (fun _ => p) (Heap.cell p (.loc q)) a z ↔ z = some (Heap.cell p (.int (key q)))) :
    ∀ q r, key q = key r := by
  intro q r
  obtain ⟨p,t⟩ := InfiniteLoc.fresh [q,r]
  simp at t
  let s := swap q r
  have fixed : s.loc p = p := by simp [s,swap,t.1,t.2]
  have move : s.loc q = r := swap_left _ _
  have run := (spec p q t.1 .allFree _).mpr rfl
  have other := (hc.rename s (fun _ => p) _ _ _).mp run
  have ports : s.loc ∘ (fun _ : Fin 1 => p) = (fun _ => p) := funext fun _ => fixed
  rw [ports,s.cell,Option.map_some,s.cell,Renaming.act,Renaming.act,move,fixed] at other
  have eq := Option.some.inj ((spec p r t.2 _ _).mp other)
  simpa using congrArg (fun h => h.get p) eq

/-- With raw address literals, one branch per address would implement
the above specification. This is a countermodel to using Program alone
for admission, even though Program still implies local simulation. -/
theorem unrestricted_table (key : Loc → Int) :
    ∃ c : (Fin 1 → Loc) → Cmd Loc, (∀ ι, Program (c ι)) ∧
      (∀ p q a z, c (fun _ => p) (Heap.cell p (.loc q)) a z ↔
        z = some (Heap.cell p (.int (key q)))) ∧
      (Source c → ∀ q r, key q = key r) := by
  let c : (Fin 1 → Loc) → Cmd Loc := fun ι =>
    let p := val (.loc (ι 0))
    choice fun b => branch (equal (load p) (val (.loc b)))
      (store p (val (.int (key b)))) diverge
  have run (p q : Loc) (a : Allocator Loc) (z) :
      c (fun _ => p) (Heap.cell p (.loc q)) a z ↔ z = some (Heap.cell p (.int (key q))) := by
    have atSlot := slot_val p (Heap.get_cell p (.loc q))
    have eq (b : Loc) : equal (load (val (.loc p))) (val (.loc b))
        (Heap.cell p (.loc q)) = some (.bool (decide (q = b))) := by simp [equal,load,val]
    simp only [c,choice,branch,eq]
    constructor
    · rintro ⟨b,t⟩
      by_cases e : q = b
      · subst b
        simp only [decide_true,store,atSlot,val] at t
        simpa [Heap.cell] using t
      · simp [e,diverge] at t
    · intro t
      refine ⟨q,?_⟩
      simp only [decide_true,store,atSlot,val]
      simpa [Heap.cell] using t
  refine ⟨c,?_,run,fun u => u.no_table key (fun p q _ => run p q)⟩
  intro ι
  letI : Nonempty Loc := ⟨ι 0⟩
  exact .choice (fun _ => .branch (.equal (.load (.val _)) (.val _))
    (.store (.val _) (.val _)) .diverge)

/-- Checking after instantiation is insufficient even without a choice.
The host looks at the port and chooses a different Boolean constant. -/
theorem after_instantiation {p q : Loc} (ne : p ≠ q) :
    ∃ c : (Fin 1 → Loc) → Cmd Loc,
      (∀ ι, ∃ d, Source d ∧ c ι = d ι) ∧ ¬ Source c := by
  let write (b : Bool) (ι : Fin 1 → Loc) := store (val (.loc (ι 0))) (val (.bool b))
  let c (ι : Fin 1 → Loc) := write (decide (ι 0 = p)) ι
  refine ⟨c,fun ι => ⟨write (decide (ι 0 = p)),.store (.port 0) (.lit (.bool _)),rfl⟩,?_⟩
  intro u
  have run (b : Loc) (a : Allocator Loc) (z) :
      c (fun _ => b) (Heap.cell b .unit) a z ↔
      z = some (Heap.cell b (.bool (decide (b = p)))) := by
    simp only [c,write,store,slot_val b (Heap.get_cell b .unit),val]
    simp [Heap.cell]
  let s := swap p q
  have e : s.loc ∘ (fun _ : Fin 1 => p) = (fun _ => q) := funext fun _ => swap_left _ _
  have t := (u.rename s (fun _ => p) _ _ _).mp ((run p .allFree _).mpr rfl)
  rw [e,s.cell,Option.map_some,s.cell,show s.loc p = q from swap_left p q,Renaming.act,
    Renaming.act] at t
  have eq := Option.some.inj ((run q _ _).mp t)
  simpa [ne.symm] using congrArg (fun h => h.get q) eq

/-- A policy can determine a fresh address. But uniform source code
cannot, for every such policy, emit a nonconstant set of integer replies
indexed by that identity alone. No assumption on later queries. -/
theorem Source.no_offer_table {c : (Fin 1 → Loc) → Cmd Loc} (hc : Source c)
    (p : Loc) (replies : Loc → Int → Prop)
    (spec : ∀ q, p ≠ q → ∀ a : Allocator Loc,
      (∀ b, a.offers (Heap.cell p .unit) b ↔ b = q) →
      ∀ i, c (fun _ => p) (Heap.cell p .unit) a (some (Heap.cell p (.int i))) ↔ replies q i)
    {q r : Loc} (pq : p ≠ q) (pr : p ≠ r) (i : Int) :
    replies q i ↔ replies r i := by
  let s := swap q r
  have fixed : s.loc p = p := by simp [s,swap,pq,pr]
  have move : s.loc q = r := swap_left _ _
  let a := prefer (fun _ : Heap Loc => q)
  have free : (Heap.cell p .unit).get q = none := Heap.get_other _ _ pq.symm
  have u : ∀ b, a.offers (Heap.cell p .unit) b ↔ b = q :=
    prefer_free (pick := fun _ => q) free
  have v : ∀ b, (s.policy a).offers (Heap.cell p .unit) b ↔ b = r := by
    intro b
    change a.offers (s.heap (Heap.cell p .unit)) (s.loc b) ↔ _
    rw [s.cell,fixed,Renaming.act,u]
    exact ⟨fun e => (s.loc_loc b).symm.trans ((congrArg s.loc e).trans move),
      fun e => by rw [e,← move,s.loc_loc]⟩
  have ports : s.loc ∘ (fun _ : Fin 1 => p) = (fun _ => p) := funext fun _ => fixed
  rw [← spec q pq a u,← spec r pr _ v,hc.rename s]
  rw [ports,s.cell,Option.map_some,s.cell,Renaming.act,Renaming.act,fixed]

end
end CSL.Cmd
