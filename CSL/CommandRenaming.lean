import CSL.CommandSource
import CSL.CommandPermutation

/-! Rename declared parameters, stored pointers and the hidden policy
together. An embedding may leave addresses reserved outside its image.
Arbitrary permutations give the original two-way statement. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {v : Value Loc}
  {p e : (Fin n → Loc) → Expr Loc} {c k : (Fin n → Loc) → Cmd Loc}

omit [InfiniteLoc Loc] in
theorem Literal.mapLoc (h : Literal v) (f : Loc → Loc) : v.mapLoc f = v := by
  induction h <;> simp_all

theorem Operand.embed (u : Operand e) (s : Embedding Loc) (ι : Fin n → Loc) (h : Heap Loc) :
    e (s.loc ∘ ι) (s.heap h) = (e ι h).map (Value.mapLoc s.loc) := by
  induction u with
  | lit t => simp only [val,Option.map_some,t.mapLoc s.loc]
  | port i => rfl
  | @load d _ ih =>
    simp only [Cmd.load,ih]
    cases d ι h with
    | none => rfl
    | some w => cases w <;> simp
  | @equal d f _ _ l r =>
    simp only [Cmd.equal,l,r]
    cases d ι h <;> cases f ι h <;> simp
  | @arith op d f _ _ l r =>
    simp only [Cmd.arith,l,r]
    cases d ι h with
    | none => rfl
    | some x =>
      cases f ι h with
      | none => rfl
      | some y => cases x <;> cases y <;> rfl
  | @less d f _ _ l r =>
    simp only [Cmd.less,l,r]
    cases d ι h with
    | none => rfl
    | some x =>
      cases f ι h with
      | none => rfl
      | some y => cases x <;> cases y <;> rfl
  | @select t d f _ _ _ i l r =>
    simp only [Cmd.select,i,l,r]
    cases t ι h with
    | none => rfl
    | some v =>
      cases v with
      | bool b => cases b <;> rfl
      | _ => rfl

private theorem slot_rename (u : Operand p) (s : Embedding Loc) (ι : Fin n → Loc) (h : Heap Loc) :
    slot (p (s.loc ∘ ι)) (s.heap h) = (slot (p ι) h).map s.loc := by
  simp only [slot,u.embed s ι h]
  cases p ι h with
  | none => rfl
  | some w =>
    cases w with
    | loc q => cases m : h.get q <;> simp [m]
    | _ => rfl

private def transports (s : Embedding Loc) (c k : Cmd Loc) :=
  ∀ h a z, k (s.heap h) (s.policy a) z ↔ ∃ o, c h a o ∧ z = o.map s.heap

private theorem rename_seq {f g j l : Cmd Loc} {s : Embedding Loc}
    (left : transports s f g) (right : transports s j l) :
    transports s (f ;; j) (g ;; l) := by
  intro h a z
  simp only [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨rfl,u⟩|⟨r,u,v⟩)
    · obtain ⟨(_|x),m,e⟩ := (left h a none).mp u
      · exact ⟨none,.inl ⟨rfl,m⟩,rfl⟩
      · cases e
    · obtain ⟨(_|x),m,e⟩ := (left h a (some r)).mp u
      · cases e
      cases Option.some.inj e
      obtain ⟨o,k,t⟩ := (right x a z).mp v
      exact ⟨o,.inr ⟨x,m,k⟩,t⟩
  · rintro ⟨o,(⟨rfl,m⟩|⟨x,m,t⟩),rfl⟩
    · exact .inl ⟨rfl,(left ..).mpr ⟨none,m,rfl⟩⟩
    · exact .inr ⟨s.heap x,(left ..).mpr ⟨_,m,rfl⟩,(right ..).mpr ⟨_,t,rfl⟩⟩

private theorem rename_choice {I : Type} [Nonempty I] {f g : I → Cmd Loc} {s : Embedding Loc}
    (each : ∀ i, transports s (f i) (g i)) :
    transports s (choice f) (choice g) := by
  intro h a z
  constructor
  · rintro ⟨i,m⟩
    obtain ⟨o,v,k⟩ := (each i h a z).mp m
    exact ⟨o,⟨i,v⟩,k⟩
  · rintro ⟨o,⟨i,m⟩,k⟩
    exact ⟨i,(each i h a z).mpr ⟨o,m,k⟩⟩

private theorem rename_branch {f g j l : Cmd Loc} {s : Embedding Loc}
    {ι : Fin n → Loc} (t : Operand e)
    (yes : transports s f g) (no : transports s j l) :
    transports s (branch (e ι) f j) (branch (e (s.loc ∘ ι)) g l) := by
  intro h a z
  simp only [branch,t.embed s ι h]
  cases e ι h with
  | none => simp
  | some v =>
    cases v with
    | bool b =>
      cases b
      · exact no h a z
      · exact yes h a z
    | _ => simp

private theorem rename_skip (s : Embedding Loc) : transports s skip skip := by
  intro h a z
  change z = some (s.heap h) ↔ ∃ o, o = some h ∧ _
  simp

private theorem rename_alloc (d : Operand p) (u : Operand e)
    (s : Embedding Loc) (ι : Fin n → Loc) :
    transports s (alloc (p ι) (e ι)) (alloc (p (s.loc ∘ ι)) (e (s.loc ∘ ι))) := by
  intro h a z
  simp only [alloc,u.embed s ι h,slot_rename d s ι h]
  cases e ι h with
  | none => simp
  | some w =>
    cases slot (p ι) h with
    | none => simp
    | some q =>
      simp only [Option.map_some]
      constructor
      · rintro ⟨y,t,rfl⟩
        obtain ⟨b,m,rfl⟩ := (s.offers ..).mp t
        exact ⟨_,⟨b,m,rfl⟩,by simp [s.put]⟩
      · rintro ⟨_,⟨b,t,rfl⟩,rfl⟩
        exact ⟨s.loc b,(s.offers ..).mpr ⟨b,t,rfl⟩,by simp [s.put]⟩

/-- Every global outcome under a transported policy comes from one
local outcome, including faults. A mere correspondence at image
points would not exclude additional intermediate results. -/
theorem Source.embed (u : Source c) (s : Embedding Loc) (ι : Fin n → Loc) :
    ∀ h a z, c (s.loc ∘ ι) (s.heap h) (s.policy a) z ↔
      ∃ o, c ι h a o ∧ z = o.map s.heap := by
  change transports s (c ι) (c (s.loc ∘ ι))
  induction u with
  | skip => exact rename_skip s
  | diverge => intro h a z; simp [Cmd.diverge]
  | @store d e l r =>
    intro h a z
    simp only [Cmd.store,r.embed s ι h,slot_rename l s ι h]
    cases e ι h <;> cases slot (d ι) h <;> simp [s.put]
  | alloc l r => exact rename_alloc l r s ι
  | @free d t =>
    intro h a z
    simp only [Cmd.free,slot_rename t s ι h]
    cases slot (d ι) h <;> simp [s.put]
  | seq _ _ l r => exact rename_seq l r
  | choice _ ih => exact rename_choice ih
  | branch t _ _ l r => exact rename_branch t l r
  | @loop t k l _ ih =>
    have each (i) : transports s (approx (t ι) (k ι) i)
        (approx (t (s.loc ∘ ι)) (k (s.loc ∘ ι)) i) := by
      induction i with
      | zero => intro h a z; simp [approx,Cmd.diverge]
      | succ _ step => exact rename_branch l (rename_seq ih step) (rename_skip s)
    exact rename_choice each

omit [InfiniteLoc Loc] in
theorem Literal.permute (h : Literal v) (s : Permutation Loc) : s.act v = v := h.mapLoc s.loc

theorem Operand.permute (u : Operand e) (s : Permutation Loc) (ι : Fin n → Loc) (h : Heap Loc) :
    e (s.loc ∘ ι) (s.heap h) = (e ι h).map s.act :=
  u.embed s.embedding ι h

theorem Source.permute (u : Source c) (s : Permutation Loc) (ι : Fin n → Loc) :
    ∀ h a z, c ι h a z ↔ c (s.loc ∘ ι) (s.heap h) (s.policy a) (z.map s.heap) := by
  intro h a z
  have m := u.embed s.embedding ι h a (z.map s.heap)
  rw [s.embedding_policy] at m
  refine ⟨fun t => m.mpr ⟨z,t,rfl⟩,fun t => ?_⟩
  obtain ⟨o,v,w⟩ := m.mp t
  change z.map s.heap = o.map s.heap at w
  have e : z = o := Option.map_injective s.embedding.heap_inj w
  exact e.symm ▸ v

/- The previously used involution statements follow without a second
induction. They are also used by the address-table counterexamples. -/
omit [InfiniteLoc Loc] in
theorem Literal.rename (h : Literal v) (s : HeapLang.Renaming Loc) : s.act v = v := by
  simpa only [Permutation.of_act] using h.permute (Permutation.ofInvolution s)

theorem Operand.rename (u : Operand e) (s : HeapLang.Renaming Loc) (ι : Fin n → Loc) (h : Heap Loc) :
    e (s.loc ∘ ι) (s.heap h) = (e ι h).map s.act := by
  simpa only [Permutation.of_loc,Permutation.of_heap,Permutation.of_act] using
    u.permute (Permutation.ofInvolution s) ι h

theorem Source.rename (u : Source c) (s : HeapLang.Renaming Loc) (ι : Fin n → Loc) :
    ∀ h a z, c ι h a z ↔ c (s.loc ∘ ι) (s.heap h) (s.policy a) (z.map s.heap) := by
  simpa only [Permutation.of_loc,Permutation.of_heap,Permutation.of_policy] using
    u.permute (Permutation.ofInvolution s) ι

end
end CSL.Cmd
