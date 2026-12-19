import CSL.JointCut

/-! Small ordinary intermediate contracts. A joint implication with
I antecedents needs at most one direct success case and one conditional
case per antecedent. This number is sharp for a single disjunction of
union-closed, order-convex contracts. -/
namespace CSL
noncomputable section
variable {Loc I J : Type} [InfiniteLoc Loc] {P : Ctx Loc} {f g : Comp Loc}

/-- Only the proof constructing the row predicates uses extra calls.
Both public component specifications use the given programs unchanged.
All the conditional cases have the same progress test. -/
theorem joint_cut_by_bounds (A : I → Value Loc → HProp Loc) (B : Value Loc → HProp Loc) :
    let C := fun U W : Value Loc → HProp Loc => Both (Upper (Atom U)) (Lower (Upper (Atom W)))
    HasCut P f g (fun r => (∀ i, Lower (Upper (Atom (A i))) r) → Lower (Upper (Atom B)) r) ↔
    ∃ (U D L : Value Loc → HProp Loc) (E : I → Value Loc → HProp Loc),
      Triple P f (fun s => C U D s ∨ ∃ i, C (E i) L s) ∧
      Triple (C U D) g (Lower (Upper (Atom B))) ∧
      ∀ i, Triple (C (E i) L) g (fun r => Lower (Upper (Atom (A i))) r → Lower (Upper (Atom B)) r) := by
  intro C
  constructor
  · intro t
    let enc := fun (W : Value Loc → HProp Loc) p h => ∃ v, p = Value.pair .unit v ∧ W v h
    let U := fun v h => Triple (AtRow (v,h)) (Bind.withFallback g) (fun _ => True)
    let D := fun v h => Triple (AtRow (v,h)) g (Lower (Upper (Atom B)))
    let L := fun v h => Triple (AtRow (v,h)) g (fun _ => True)
    let E := fun i v h => Triple (AtRow (v,h)) (Bind.withFallback g) (fun s =>
      Lower (Upper (Atom (enc (A i)))) s → Lower (Upper (Atom (enc B))) s)
    have live : wp g (fun _ => True) = C U L := wp_validity _
    refine ⟨U,D,L,E,(cut_iff_wp.mp t).weaken ?_,?_,?_⟩
    · intro r m
      obtain ⟨a,p⟩ := (wp_implication g A B r).mp m
      rw [live] at a
      by_cases d : Lower (Upper (Atom D)) r
      · exact .inl ⟨a.1,d⟩
      apply Or.inr
      apply Classical.byContradiction; intro no
      apply d
      apply p
      intro i
      apply Classical.byContradiction; intro miss
      refine no ⟨i,upper_atom.mpr ?_,a.2⟩
      exact fun x h => Classical.byContradiction fun bad => miss (lower_upper_atom.mpr ⟨x,h,bad⟩)
    · intro X pre
      obtain ⟨r,k,u,d⟩ := pre
      obtain ⟨x,m,b⟩ := lower_upper_atom.mp d
      have z : Triple (AtRow x) g (Lower (Upper (Atom B))) := b
      have p : wp g (fun _ => True) r := by
        rw [live]
        exact ⟨u,lower_upper_atom.mpr ⟨x,m,z.weaken (fun _ _ => trivial)⟩⟩
      obtain ⟨s,h,_⟩ := wp_iff.mp p X k
      obtain ⟨a,v⟩ := origin k m
      obtain ⟨y,w,q⟩ := (hit_at_row.mp z a).2
      exact ⟨s,h,lower_upper_atom.mpr ⟨y,(exit_iff h _).mpr ⟨a,x,v,w⟩,q⟩⟩
    · intro i
      apply triple_iff_wp.mpr
      rintro r ⟨u,l⟩
      have p : wp g (fun _ => True) r := by
        rw [live]
        refine ⟨upper_atom.mpr ?_,l⟩
        intro x h
        exact Triple.weaken (show E i x.1 x.2 from upper_atom.mp u h) (fun _ _ => trivial)
      apply Triple.weaken ((wp_implication g (fun _ : Unit => A i) B r).mpr
        ⟨p,?_⟩) (fun _ imp hit => imp (fun _ => hit))
      intro hits
      obtain ⟨x,h,bad⟩ := lower_upper_atom.mp (hits ())
      exact False.elim (bad (upper_atom.mp u h))
  · rintro ⟨U,D,L,E,t,a,b⟩
    refine ⟨_,t,?_⟩
    apply triple_iff_wp.mpr
    rintro s (u|⟨i,u⟩)
    · exact Triple.weaken (triple_iff_wp.mp a u) (fun _ h _ => h)
    · exact Triple.weaken (triple_iff_wp.mp (b i) u) (fun _ h hits => h (hits i))


/-- Every branch in joint_cut_by_bounds is closed under binary unions
and under intermediate groups. -/
theorem bounds_mix (U W : Value Loc → HProp Loc) :
    let C := Both (Upper (Atom U)) (Lower (Upper (Atom W)))
    (∀ r s, C r → C s → C (r.union s)) ∧
      (∀ r s t, C r → C t → r ≤ s → s ≤ t → C s) := by
  intro C
  have mid (r s t) (p : C r) (q : C s) (d : r ≤ t) (u : t ≤ r.union s) : C t := by
    obtain ⟨x,m,w⟩ := lower_upper_atom.mp p.2
    refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨x,d m,w⟩⟩
    intro y h
    exact (u h).elim (fun a => upper_atom.mp p.1 a) (fun a => upper_atom.mp q.1 a)
  exact ⟨fun r s p q => mid r s _ p q (fun _ h => .inl h) (Group.incl_refl _),
    fun r s t p q d u => mid r t s p q d (fun _ h => .inr (u h))⟩

/-- The two calls are identities and all input heaps are empty.
The n deletion groups and the full successful group must select
different branches. The bound concerns a single disjunction only. -/
theorem alternatives_minimum (n : Nat) (M : J → Ctx Loc)
    (merge : ∀ j r s, M j r → M j s → M j (r.union s))
    (convex : ∀ j r s t, M j r → M j t → r ≤ s → s ≤ t → M j s) :
    let a : Fin n → Row Loc := fun i => (.int i.val,.emp)
    let b : Row Loc := (.bool true,.emp)
    let Q := fun r => (∀ i, Lower (AtRow (a i)) r) → Lower (AtRow b) r
    Triple (Both (Upper (Atom fun _ => emp)) Q) (CSL.ret id) (Alt M) →
    Triple (Alt M) (CSL.ret id) Q →
    ∃ pick : Option (Fin n) → J, ∀ i j, pick i = pick j → i = j := by
  intro a b Q u v
  have first := triple_iff_wp.mp u
  have last := triple_iff_wp.mp v
  rw [wp_identity] at first last
  let r : Cap Loc := ⟨fun x => x = (.unit,.emp) ∨ ∃ i, x = a i,_,.inl rfl⟩
  let s : Option (Fin n) → Cap Loc
    | none => r.union (Group.one b)
    | some i => ⟨fun x => r.has x ∧ x ≠ a i,(.unit,.emp),.inl rfl,by simp [a]⟩
  have bad : ¬ Q r := by
    intro t
    rcases lower_atRow.mp (t (fun i => lower_atRow.mpr (.inr ⟨i,rfl⟩))) with e|⟨i,e⟩
    · simp [b] at e
    · simp [a,b] at e
  have allowed (j) : Alt M (s j) := by
    apply first
    have clean (x) (h : r.has x) : emp x.2 := by rcases h with rfl|⟨i,rfl⟩ <;> rfl
    cases j with
    | none =>
      refine ⟨upper_atom.mpr ?_,fun _ => lower_atRow.mpr (.inr rfl)⟩
      rintro x (p|rfl)
      · exact clean x p
      · rfl
    | some i =>
      refine ⟨upper_atom.mpr (fun x m => clean x m.1),?_⟩
      intro h; exact False.elim ((lower_atRow.mp (h i)).2 rfl)
  obtain ⟨pick,p⟩ := Classical.axiomOfChoice allowed
  have apart (i) (j) (ne : some i ≠ j) (eq : pick (some i) = pick j) : False := by
    have present : (s j).has (a i) := by
      cases j with
      | none => exact .inl (.inr ⟨i,rfl⟩)
      | some k =>
        refine ⟨.inr ⟨i,rfl⟩,?_⟩
        intro e
        exact ne (congrArg some (Fin.ext (Int.ofNat.inj (Value.int.inj (congrArg Prod.fst e)))))
    have both := merge _ _ _ (p (some i)) (show M (pick (some i)) (s j) by rw [eq]; exact p j)
    apply bad
    apply last
    refine ⟨_,convex _ _ r _ (p (some i)) both (fun _ m => m.1) ?_⟩
    intro x m
    by_cases e : x = a i
    · exact .inr (e.symm ▸ present)
    · exact .inl ⟨m,e⟩
  refine ⟨pick,?_⟩
  rintro (_|i) (_|j) e
  · rfl
  · exact False.elim (apart j none (by simp) e.symm)
  · exact False.elim (apart i none (by simp) e)
  · exact Classical.byContradiction fun h => apart i (some j) h e

end
end CSL
