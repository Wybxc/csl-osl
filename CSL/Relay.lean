import CSL.Gate
import CSL.Queue

/-! Fan-in with partial ownership. Only acknowledged sources own a ledger.
The other mailboxes need a signal but need not have any ledger at all.
No concrete implementation of the three service contracts is imported. -/
namespace CSL.Relay
noncomputable section
open Receipt Gate Queue

structure Routes (Loc I : Type) [InfiniteLoc Loc] where
  enabled : I → Bool
  dest : I → Nat
  old : I → Value Loc
  payload : I → Group (Heap Loc)
  live : ∃ i, enabled i = true

variable {Loc : Type} [InfiniteLoc Loc] {I : Type} {p j : Loc}
  {f k s : Comp Loc}

abbrev Active (a : Routes Loc I) := {i // a.enabled i = true}
instance (a : Routes Loc I) : Nonempty (Active a) := by
  obtain ⟨i,h⟩ := a.live; exact ⟨⟨i,h⟩⟩

def received (p j : Loc) (n : Nat) (w : Value Loc) : Row Loc :=
  (request n,(Heap.cell p (.bool true)).join (Heap.cell j w))

def incoming (a : Routes Loc I) (p j : Loc) (i : I) : Ctx Loc :=
  if a.enabled i then
    Sep (AtRow (received p j (a.dest i) (a.old i))) (· = a.payload i)
  else Upper (Atom fun v h => v = request (a.dest i) ∧ flagged p false h)

def inputs [Nonempty I] (a : Routes Loc I) (p j : Loc) : Ctx Loc := SumOf (incoming a p j)

def positive (a : Routes Loc I) (p j : Loc) : Ctx Loc :=
  SumOf (fun i : Active a =>
    Sep (AtRow (received p j (a.dest i.val) (a.old i.val))) (· = a.payload i.val))

def result (a : Routes Loc I) (j : Loc) : Ctx Loc :=
  Atom (fun v f => ∃ i : Active a, ∃ b h, (a.payload i.val).has h ∧
    (v,f) = attach (after j (a.dest i.val) b) h)

def covered (a : Routes Loc I) : Prop :=
  ∀ i, ∃ m : Active a, a.dest m.val = a.dest i

def serves (a : Routes Loc I) : Ctx Loc :=
  AllOf fun i => AllOf fun b => Lower (Upper (Atom fun v _ => v = entry (a.dest i) b))

def process (k s : Comp Loc) (p j : Loc) : Comp Loc :=
  input fun v => free (Value.loc p) ;; constVal start ;; (waitFor k ;; constVal v ;; submit s j)

def relay (f k s : Comp Loc) (p j : Loc) : Comp Loc :=
  f ;; process k s p j

theorem source_flag (a : Routes Loc I) (i : I) :
    incoming a p j i ⊢ᶜ Upper (Atom (fun _ => flagged p (a.enabled i))) := by
  intro r h; apply upper_atom.mpr
  unfold incoming at h
  cases e : a.enabled i
  · rw [e,ite_eq_right (by decide)] at h
    exact fun _ hx => (upper_atom.mp h hx).2
  · rw [e,ite_eq_left rfl] at h
    obtain ⟨u,t,_,rfl,g,_⟩ := h
    rintro _ ⟨x,m,hx,_,rfl⟩
    have k : x = received p j (a.dest i) (a.old i) := (g x).mp hx
    subst x
    exact Heap.join_owned (Heap.join_owned (Heap.get_cell p (.bool true)))

/-- The full slice is the union of all and only enabled contributions.
Their destinations and payload descriptions may overlap. -/
theorem select_positive [Nonempty I] (a : Routes Loc I) :
    inputs a p j ⊢ᶜ Selected (fun _ => installed p) (fun _ => flagged p true) (positive a p j) := by
  rintro _ ⟨u,rfl,g⟩
  have observed (i) := upper_atom.mp (source_flag (p := p) (j := j) a i (g i))
  refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ?_,?_⟩
  · rintro x ⟨i,h⟩; exact ⟨_,observed i h⟩
  · obtain ⟨i,e⟩ := a.live
    obtain ⟨x,hx⟩ := (u i).live
    exact ⟨x,⟨i,hx⟩,e ▸ observed i hx⟩
  · intro r h
    refine ⟨fun i => u i.val,?_,?_⟩
    · apply Group.ext; intro x; rw [h]
      constructor
      · rintro ⟨⟨i,e⟩,b⟩
        have m : a.enabled i = true :=
          Value.bool.inj (Option.some.inj ((observed i e).symm.trans b))
        exact ⟨⟨i,m⟩,e⟩
      · rintro ⟨⟨i,m⟩,e⟩
        exact ⟨⟨i,e⟩,m ▸ observed i e⟩
    · intro i
      simpa [incoming,i.property] using g i.val

theorem remove_signal (ne : p ≠ j) (n : Nat) (w : Value Loc) :
    Triple (AtRow (received p j n w)) (free (Value.loc p))
      (AtRow (Value.unit,Heap.cell j w)) := by
  have t := Triple.free (Value.loc p) (.bool true) (request n)
  rw [atom_cell,unit_emp] at t
  simpa only [attach,received,Heap.emp_join] using
    t.frame_row (.free _) (cell_disjoint ne (.bool true) w)

theorem begin_wait (j : Loc) (w : Value Loc) :
    AtRow (start,Heap.cell j w) ⊢ᶜ Resource (pt (Value.loc j) w) batch := by
  rw [pt_loc]
  intro r h
  obtain ⟨s,Z,d,e⟩ := attach_empty start (Heap.cell j w) h
  refine ⟨s,Z,d,upper_atom.mpr ?_,s,Group.incl_refl _,e⟩
  intro x hx; exact .inl ((e x).mp hx)

theorem process_prog (plan : Planner k) (service : Service s) (p j : Loc) :
    Prog (process k s p j) :=
  .input fun _ => .seq (.seq (.free _) (.constVal _)) (.seq (.seq plan.waitProg (.constVal _)) (service.submitProg j))

theorem relay_prog (gate : Filter p f) (plan : Planner k) (service : Service s) (j : Loc) :
    Prog (relay f k s p j) := .seq gate.program (process_prog plan service p j)

theorem process_one (ne : p ≠ j) (plan : Planner k) (service : Service s) (n : Nat) (w : Value Loc) :
    Triple (AtRow (received p j n w)) (process k s p j) (logged j n) := by
  unfold process
  apply Triple.dispatch
  exact ((remove_signal ne n w).bind (Triple.const _ _)).bind
    ((plan.client service j w n).strengthen (begin_wait j w))

theorem output_union (a : Routes Loc I) (j : Loc) :
    SumOf (fun i : Active a => Sep (logged j (a.dest i.val)) (· = a.payload i.val))
      ⊢ᶜ result a j := by
  rintro _ ⟨u,rfl,g⟩ z
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨v,t,_,e,q,l⟩ := g i
    change t = a.payload i.val at l; subst t
    rw [e] at h
    obtain ⟨x,f,hx,hf,rfl⟩ := h
    have k : x = after j (a.dest i.val) true ∨ x = after j (a.dest i.val) false := (q x).mp hx
    rcases k with rfl|rfl
    · exact ⟨i,true,f,hf,rfl⟩
    · exact ⟨i,false,f,hf,rfl⟩
  · change (∃ i : Active a, ∃ b h, (a.payload i.val).has h ∧
      z = attach (after j (a.dest i.val) b) h) → _
    rintro ⟨i,b,h,hf,rfl⟩
    obtain ⟨v,t,_,e,q,l⟩ := g i
    change t = a.payload i.val at l; subst t
    refine ⟨i,?_⟩
    rw [e]
    refine ⟨_,h,(q _).mpr ?_,hf,rfl⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl

/-- Three public contracts suffice. One filter call on the entire family,
followed by one contract per positive source. No per-source wait premise. -/
theorem client [Nonempty I] (ne : p ≠ j) (gate : Filter p f) (plan : Planner k)
    (service : Service s) (a : Routes Loc I) :
    Triple (inputs a p j) (relay f k s p j) (result a j) := by
  apply ((gate.select (positive a p j)).strengthen (select_positive a)).bind
  apply Triple.weaken _ (output_union a j)
  apply Triple.sumOf
  intro i
  exact (process_one ne plan service _ _).independent
    (process_prog plan service p j) (tight_atom _) _

/-- An exact side condition for preserving *all* destination keys.
It is weaker than requiring every input source to be enabled. -/
theorem coverage_iff (a : Routes Loc I) {r : Cap Loc} (h : result a j r) :
    serves a r ↔ covered a := by
  constructor
  · intro g i
    obtain ⟨y,hy,e⟩ := lower_upper_atom.mp (g i true)
    obtain ⟨m,b,t,_,eq⟩ := (h y).mp hy
    change y = attach (after j (a.dest m.val) b) t at eq; subst y
    change (entry (a.dest m.val) b) = entry (a.dest i) true at e
    exact ⟨m,by have u := Value.int.inj (Value.pair.inj e).1; omega⟩
  · intro g i b
    obtain ⟨m,u⟩ := g i
    obtain ⟨t,ht⟩ := (a.payload m.val).live
    apply lower_upper_atom.mpr
    exact ⟨attach (after j (a.dest m.val) b) t,(h _).mpr ⟨m,b,t,ht,rfl⟩,by simp [row,attach,after,u]⟩

theorem client_iff [Nonempty I] (ne : p ≠ j) (gate : Filter p f) (plan : Planner k)
    (service : Service s) (a : Routes Loc I) (inh : ∃ r, inputs a p j r) :
    Triple (inputs a p j) (relay f k s p j) (serves a) ↔ covered a := by
  have t := client ne gate plan service a
  constructor
  · intro b
    obtain ⟨r,hr⟩ := inh
    obtain ⟨_,_,u,v⟩ := (t.both b).run (spread_sees _) hr
    exact (coverage_iff a u).mp v
  · exact fun b => t.weaken (fun _ h => (coverage_iff a h).mpr b)

end
end CSL.Relay
