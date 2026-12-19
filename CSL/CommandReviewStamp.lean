import CSL.CommandReviewClient
import CSL.CommandRequirement

/-! A later allocation can test whether two decisions can come from
the same request. Both branches allocate on exactly the same heap.
The bit stored in the receipt is invisible to the allocator. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r b : Loc} {k : Int}
  {v : Bool} {a : Allocator Loc} {h g : Heap Loc} {x : Value Loc}
  {s : Group (Heap Loc)} {X : Collect Loc (Heap Loc)}

/-- Return the ledger on approval and clear the flag before
allocating either kind of receipt. -/
def stamp (x y : Value Loc) : Cmd Loc :=
  [cmd| if: *x then (free(y) ;; *x := #() ;; *x := alloc(#true))
        else (*x := #() ;; *x := alloc(#false))]

theorem stamp_source :
    Source (fun ι : Fin 2 → Loc => stamp (.loc (ι 0)) (.loc (ι 1))) := by
  unfold stamp
  cmd_source

/-- The address is shared by two real, possibly different results. -/
def paired (q : Value Loc) : HCtx Loc := fun s =>
  ∃ x, ∀ v : Bool, Lower (Upper (Atom (hsep (pt q x) (pt x (.bool v))))) s

theorem stamp_step (m : decision (.loc q) (.loc r) k v h) (a : Allocator Loc) (z) :
    stamp (.loc q) (.loc r) h a z ↔ ∃ b, a.offers (Heap.cell q .unit) b ∧
      z = some ((Heap.cell b (.bool v)).put q (some (.loc b))) := by
  let x := Value.loc q
  have finish (w : Bool) :
      [cmd| *x := #() ;; *x := alloc(#(Value.bool w))] (Heap.cell q (.bool w)) a z ↔
        ∃ b, a.offers (Heap.cell q .unit) b ∧ z = some ((Heap.cell b (.bool w)).put q (some (.loc b))) := by
    have set o : [cmd| *x := #()] (Heap.cell q (.bool w)) a o ↔
        o = some (Heap.cell q .unit) := by simp [store,slot,val,x,Heap.cell]
    rw [seq_single _ set]
    simp only [alloc,val,show slot (val x) (Heap.cell q .unit) = some q from slot_val q (Heap.get_cell ..)]
    apply exists_congr
    intro d
    apply and_congr_right
    intro _
    have eq : ((Heap.cell q .unit).put d (some (.bool w))).put q (some (.loc d)) =
        (Heap.cell d (.bool w)).put q (some (.loc d)) := by
      ext i
      by_cases e : i = q
      · subst i; simp
      rw [Heap.get_other _ _ e,Heap.get_other _ _ e]
      by_cases t : i = d
      · subst i; simp
      simp [Heap.cell,Heap.get_other _ _ t,Heap.get_other _ _ e]
    rw [eq]
  have flag : [operand| *x] h = some (.bool v) := load_cell m
  change stamp x _ h a z ↔ _
  rw [stamp,branch,flag]
  cases v with
  | false =>
    simp only [decision,Bool.false_eq_true,↓reduceIte,hsep_emp,pt_loc] at m
    subst h
    exact finish false
  | true =>
    simp only [decision,↓reduceIte] at m
    rw [hsep_comm,cell_split r,pt_loc] at m
    obtain ⟨y,away,rfl,rfl⟩ := m
    have release o : [cmd| free(#(Value.loc r))]
        ((Heap.cell q (.bool true)).put r (some (.int k))) a o ↔
        o = some (Heap.cell q (.bool true)) := by
      simp [free,slot,val,Heap.put_same away]
    exact (seq_single [cmd| *x := #() ;; *x := alloc(#true)] release z).trans (finish true)

private theorem stamp_hit (m : decision (.loc q) (.loc r) k v h) {u : Bool}
    (run : stamp (.loc q) (.loc r) h a (some g))
    (hit : hsep (pt (.loc q) x) (pt x (.bool u)) g) :
    v = u ∧ ∃ b, x = .loc b ∧ a.offers (Heap.cell q .unit) b := by
  obtain ⟨b,offer,e⟩ := (stamp_step m a _).mp run
  cases Option.some.inj e
  have ne : b ≠ q := by rintro rfl; simpa using a.clear offer
  have eq : Value.loc b = x := Option.some.inj ((Heap.get_put ..).symm.trans (load_cell hit))
  subst x
  rw [hsep_comm] at hit
  have read : ((Heap.cell b (.bool v)).put q (some (.loc b))).get b = some (.bool u) :=
    load_cell hit
  rw [Heap.get_other _ _ ne,Heap.get_cell] at read
  exact ⟨Value.bool.inj (Option.some.inj read),b,rfl,offer⟩


theorem decision_cases (m : Plus (Atom (decision (.loc q) (.loc r) k true))
    (Atom (decision (.loc q) (.loc r) k false)) s) (h : Heap Loc) :
    s.has h ↔ ∃ v, decision (.loc q) (.loc r) k v h := by
  obtain ⟨l,f,rfl,y,n⟩ := plus_iff.mp m
  constructor
  · rintro (a|b)
    · exact ⟨true,(y h).mp a⟩
    · exact ⟨false,(n h).mp b⟩
  · rintro ⟨(_|_),u⟩
    · exact .inr ((n h).mpr u)
    · exact .inl ((y h).mpr u)

/-- Sharing one policy is sufficient. In general the two families
of offers need only intersect at the common allocation heap. -/
theorem stamp_iff (obs : Sees X s)
    (m : Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false)) s) :
    Sat (observe (extend (stamp (.loc q) (.loc r)) X)) (paired (.loc q)) ↔
      ∃ b, ∀ v, ∃ a h, X a (some h) ∧ decision (.loc q) (.loc r) k v h ∧
        a.offers (Heap.cell q .unit) b := by
  constructor
  · rintro ⟨u,out,x,both⟩
    have originOf (v : Bool) :
        ∃ b, x = .loc b ∧ ∃ a h, X a (some h) ∧ decision (.loc q) (.loc r) k v h ∧
          a.offers (Heap.cell q .unit) b := by
      obtain ⟨g,t,hit⟩ := lower_upper_atom.mp (both v)
      obtain ⟨a,h,i,o⟩ := (exit_iff out g).mp t
      obtain ⟨w,d⟩ := (decision_cases m h).mp (seen obs i)
      obtain ⟨rfl,b,e,offer⟩ := stamp_hit d o hit
      exact ⟨b,e,a,h,i,d,offer⟩
    obtain ⟨b,rfl,_⟩ := originOf true
    refine ⟨b,fun v => ?_⟩
    obtain ⟨d,e,y⟩ := originOf v
    cases Value.loc.inj e
    exact y
  · rintro ⟨b,both⟩
    let outputs := fun g => ∃ a h, X a (some h) ∧ stamp (.loc q) (.loc r) h a (some g)
    have pick (v : Bool) :
        ∃ g, outputs g ∧ hsep (pt (.loc q) (.loc b)) (pt (.loc b) (.bool v)) g := by
      obtain ⟨a,h,i,d,offer⟩ := both v
      have ne : q ≠ b := by rintro rfl; simpa using a.clear offer
      exact ⟨_,⟨a,h,i,(stamp_step d a _).mpr ⟨b,offer,rfl⟩⟩,
        cell_intro (Heap.get_other _ _ ne) ⟨_,rfl,rfl⟩⟩
    obtain ⟨g,o,_⟩ := pick true
    refine ⟨⟨outputs,g,o⟩,sees_extend obs ?_ (fun _ => Iff.rfl),
      .loc b,fun v => lower_upper_atom.mpr (pick v)⟩
    intro a h u bad
    obtain ⟨v,d⟩ := (decision_cases m h).mp (seen obs u)
    obtain ⟨_,_,e⟩ := (stamp_step d a none).mp bad
    contradiction


variable {P : HCtx Loc} {c : Cmd Loc}

theorem decision_present (m : Plus (Atom (decision (.loc q) (.loc r) k true))
    (Atom (decision (.loc q) (.loc r) k false)) s) (v : Bool) :
    ∃ g, s.has g ∧ decision (.loc q) (.loc r) k v g := by
  obtain ⟨l,f,rfl,y,n⟩ := plus_iff.mp m
  cases v
  · obtain ⟨h,t⟩ := f.live
    exact ⟨h,.inr t,(n h).mp t⟩
  · obtain ⟨h,t⟩ := l.live
    exact ⟨h,.inl t,(y h).mp t⟩

/-- A local contributor to the entire decision contract suffices.
The other inputs of P may diverge and the library may allocate. -/
theorem paired_via {F : HProp Loc}
    (all : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false))))
    (hit : P ⊢ᶜ Lower (Upper (Atom F)))
    (part : Triple (Upper (Atom F)) c (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false)))) :
    Triple P (c ;; stamp (.loc q) (.loc r)) (paired (.loc q)) := by
  rintro X ⟨s,obs,p⟩
  obtain ⟨u,out,m⟩ := all.run obs p
  rw [extend_seq,stamp_iff out m]
  obtain ⟨h,i,t⟩ := lower_upper_atom.mp (hit p)
  obtain ⟨a,x⟩ := origin obs i
  obtain ⟨group,one,ok⟩ := part.test a h (upper_atom.mpr (by rintro _ rfl; exact t))
  obtain ⟨b,offer⟩ := a.ready (Heap.cell q .unit)
  refine ⟨b,fun v => ?_⟩
  obtain ⟨g,y,d⟩ := decision_present ok v
  exact ⟨a,g,step.mpr ⟨h,x,(one.mem g).mpr y⟩,d,offer⟩

end
end CSL.Cmd.Settlement
