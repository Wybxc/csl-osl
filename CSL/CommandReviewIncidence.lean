import CSL.CommandReceiptProduct

/-! Incidence at the allocation site. The two status values need not
be generated under the same policy for a given family of inputs.
A universal client specification allows us to vary that family. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int} {h : Heap Loc}
  {s : Group (Heap Loc)} {X : Collect Loc (Heap Loc)} {P : HCtx Loc} {c : Cmd Loc}

theorem framed_decision {old : Value Loc} (m : Resource (pt (.loc t) old)
    (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false))) s) (i : s.has h) :
    ∃ v, hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) old) h := by
  obtain ⟨u,p,part,_⟩ := m
  obtain ⟨y,f,d,rfl,a,b⟩ := part h i
  obtain ⟨v,e⟩ := (decision_cases p y).mp a
  exact ⟨v,y,f,d,rfl,e,b⟩

theorem framed_present {old : Value Loc} (m : Resource (pt (.loc t) old)
    (Plus (Atom (decision (.loc q) (.loc r) k true))
      (Atom (decision (.loc q) (.loc r) k false))) s) (v : Bool) :
    ∃ g, s.has g ∧ hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) old) g := by
  obtain ⟨u,p,_,give⟩ := m
  obtain ⟨y,i,a⟩ := decision_present p v
  obtain ⟨f,d,b,j⟩ := give y i
  exact ⟨_,j,y,f,d,rfl,a,b⟩

/-- The whole product and the common subproduct have different
quantifiers on the actual offers made by the incoming policies. -/
theorem publication (qt : q ≠ t) (obs : Sees X s)
    (m : Resource (pt (.loc t) .unit)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))) s) :
    let A := fun b v => ∃ a h, X a (some h) ∧
      hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) h ∧
      a.offers ((Heap.cell q .unit).join (Heap.cell t .unit)) b
    ∃ u, Sees (extend (stamp (.loc q) (.loc r) ;; publish (.loc q) (.loc t)) X) u ∧
      (issued (.loc q) (.loc t) u ↔ ∀ b v, A b v → ∀ w, A b w) ∧
      (Lower (issued (.loc q) (.loc t)) u ↔ ∃ b, ∀ v, A b v) := by
  intro A
  have legal : ∀ b v, A b v → b ≠ q ∧ b ≠ t := by
    rintro b v ⟨a,_,_,_,o⟩
    obtain ⟨l,u⟩ := (Heap.join_none ..).mp (a.clear o)
    exact ⟨by rintro rfl; simp at l,by rintro rfl; simp at u⟩
  obtain ⟨h,i⟩ := s.live
  obtain ⟨v,d⟩ := framed_decision m i
  obtain ⟨a,x⟩ := origin obs i
  obtain ⟨b,o⟩ := a.ready ((Heap.cell q .unit).join (Heap.cell t .unit))
  let u : Group (Heap Loc) :=
    ⟨fun g => ∃ j w, A j w ∧ g = (blank q j).join (Heap.cell t (.bool w)),
      _,b,v,⟨a,h,x,d,o⟩,rfl⟩
  refine ⟨u,sees_extend obs ?_ ?_,issued_all qt legal (fun _ => Iff.rfl),
    issued_some qt legal (fun _ => Iff.rfl)⟩
  · intro δ y j bad
    obtain ⟨_,dy⟩ := framed_decision m (seen obs j)
    obtain ⟨_,_,e⟩ := (issue_step qt dy δ none).mp bad
    contradiction
  intro g
  constructor
  · rintro ⟨l,w,⟨δ,y,j,dy,p⟩,rfl⟩
    exact ⟨δ,y,j,(issue_step qt dy δ _).mpr ⟨l,p,rfl⟩⟩
  · rintro ⟨δ,y,j,e⟩
    obtain ⟨w,dy⟩ := framed_decision m (seen obs j)
    obtain ⟨l,p,eq⟩ := (issue_step qt dy δ _).mp e
    exact ⟨l,w,⟨δ,y,j,dy,p⟩,Option.some.inj eq⟩


/-- One address can be reserved for a single policy/input occurrence
by choosing the policies of the other occurrences. No determinacy or
offer monotonicity of c is used. A silent occurrence is harmless. -/
theorem issued_iff (qt : q ≠ t)
    (all : Triple P c (Resource (pt (.loc t) .unit)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))))) :
    Triple P (c ;; (stamp (.loc q) (.loc r) ;; publish (.loc q) (.loc t)))
        (issued (.loc q) (.loc t)) ↔
      ∀ s, P s → ∀ h, s.has h → ∀ a g, c h a (some g) → ∀ v,
        ∃ y, c h a (some y) ∧ hsep (decision (.loc q) (.loc r) k v) (pt (.loc t) .unit) y := by
  constructor
  · intro full s p h i a g run v
    obtain ⟨b,o⟩ := a.ready ((Heap.cell q .unit).join (Heap.cell t .unit))
    obtain ⟨e,no⟩ := avoid_ports (fun _ : Fin 1 => b)
    let Y : Collect Loc (Heap Loc) := fun δ z =>
      (δ = a ∧ z = some h) ∨ (δ = e ∧ ∃ j, s.has j ∧ z = some j)
    have obs : Sees Y s := by
      constructor
      · rintro ⟨_,⟨_,bad⟩|⟨_,_,_,bad⟩⟩ <;> contradiction
      intro j
      constructor
      · rintro ⟨_,⟨_,eq⟩|⟨_,_,m,eq⟩⟩
        · cases Option.some.inj eq; exact i
        · cases Option.some.inj eq; exact m
      · exact fun m => ⟨e,.inr ⟨rfl,j,m,rfl⟩⟩
    obtain ⟨u,out,m⟩ := all.run obs p
    obtain ⟨w,last,closed,_⟩ := publication qt out m
    have ok := full Y ⟨s,obs,p⟩
    rw [extend_seq,sat_iff last] at ok
    have atA : extend c Y a (some g) := step.mpr ⟨h,.inl ⟨rfl,rfl⟩,run⟩
    obtain ⟨v₀,d⟩ := framed_decision m (seen out atA)
    obtain ⟨δ,y,u',dy,offer⟩ := closed.mp ok b v₀ ⟨a,g,atA,d,o⟩ v
    obtain ⟨j,⟨rfl,eq⟩|⟨rfl,_⟩,run'⟩ := step.mp u'
    · cases Option.some.inj eq
      exact ⟨y,run',dy⟩
    · exact False.elim (no 0 _ offer)
  · rintro each X ⟨s,obs,p⟩
    obtain ⟨u,out,m⟩ := all.run obs p
    obtain ⟨w,last,closed,_⟩ := publication qt out m
    rw [extend_seq,sat_iff last,closed]
    rintro b v ⟨a,g,j,_,o⟩ z
    obtain ⟨h,i,run⟩ := step.mp j
    obtain ⟨y,run',d⟩ := each s p h (seen obs i) a g run z
    exact ⟨a,y,step.mpr ⟨h,i,run'⟩,d,o⟩

/-- A single guaranteed contributor suffices for the common product. -/
theorem issued_via {F : HProp Loc} (qt : q ≠ t)
    (all : Triple P c (Resource (pt (.loc t) .unit)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))))
    (hit : P ⊢ᶜ Lower (Upper (Atom F)))
    (part : Triple (Upper (Atom F)) c (Resource (pt (.loc t) .unit)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false))))) :
    Triple P (c ;; (stamp (.loc q) (.loc r) ;; publish (.loc q) (.loc t)))
      (Lower (issued (.loc q) (.loc t))) := by
  rintro X ⟨s,obs,p⟩
  obtain ⟨u,out,m⟩ := all.run obs p
  obtain ⟨_,last,_,common⟩ := publication qt out m
  rw [extend_seq,sat_iff last,common]
  obtain ⟨h,i,f⟩ := lower_upper_atom.mp (hit p)
  obtain ⟨a,x⟩ := origin obs i
  obtain ⟨y,one,ok⟩ := part.test a h (upper_atom.mpr (by rintro _ rfl; exact f))
  obtain ⟨b,o⟩ := a.ready ((Heap.cell q .unit).join (Heap.cell t .unit))
  refine ⟨b,fun v => ?_⟩
  obtain ⟨g,j,d⟩ := framed_present ok v
  exact ⟨a,g,step.mpr ⟨h,x,(one.mem g).mpr j⟩,d,o⟩

end
end CSL.Cmd.Settlement
