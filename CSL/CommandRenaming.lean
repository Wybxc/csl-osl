import CSL.CommandSource
import CSL.CommandPermutation

/-! Rename declared parameters, stored pointers and the hidden policy
together. Both directions hold under arbitrary address permutations. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {v : Value Loc}
  {p e : (Fin n → Loc) → Expr Loc} {c k : (Fin n → Loc) → Cmd Loc}

omit [InfiniteLoc Loc] in
theorem Literal.permute (h : Literal v) (s : Permutation Loc) : s.act v = v := by
  induction h <;> simp_all

theorem Operand.permute (u : Operand e) (s : Permutation Loc) (ι : Fin n → Loc) (h : Heap Loc) :
    e (s.loc ∘ ι) (s.heap h) = (e ι h).map s.act := by
  induction u with
  | lit t => simp only [val,Option.map_some,t.permute s]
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

private theorem slot_rename (u : Operand p) (s : Permutation Loc) (ι : Fin n → Loc) (h : Heap Loc) :
    slot (p (s.loc ∘ ι)) (s.heap h) = (slot (p ι) h).map s.loc := by
  simp only [slot,u.permute s ι h]
  cases p ι h with
  | none => rfl
  | some w =>
    cases w with
    | loc q => cases m : h.get q <;> simp [m]
    | _ => rfl

private theorem map_eq (s : Permutation Loc) (z o : Option (Heap Loc)) :
    z.map s.heap = o.map s.heap ↔ z = o := by
  refine ⟨fun t => ?_,fun t => congrArg _ t⟩
  have k := congrArg (Option.map s.inv.heap) t
  have back (x : Option (Heap Loc)) : (x.map s.heap).map s.inv.heap = x := by cases x <;> simp
  rwa [back,back] at k

private theorem moved (s : Permutation Loc) (z : Option (Heap Loc)) (h : Heap Loc) :
    z.map s.heap = some (s.heap h) ↔ z = some h := map_eq s z (some h)

private theorem none_iff (s : Permutation Loc) (z : Option (Heap Loc)) :
    z.map s.heap = none ↔ z = none := map_eq s z none

private def transports (s : Permutation Loc) (c k : Cmd Loc) :=
  ∀ h a z, c h a z ↔ k (s.heap h) (s.policy a) (z.map s.heap)

private theorem rename_seq {f g j l : Cmd Loc} {s : Permutation Loc}
    (left : transports s f g) (right : transports s j l) :
    transports s (f ;; j) (g ;; l) := by
  intro h a z
  simp only [seq,extend_apply,Outcome.bind_mem,none_iff]
  constructor
  · rintro (⟨t,u⟩|⟨r,u,v⟩)
    · exact .inl ⟨t,(left h a none).mp u⟩
    · exact .inr ⟨s.heap r,(left h a (some r)).mp u,(right r a z).mp v⟩
  · rintro (⟨t,u⟩|⟨r,u,v⟩)
    · exact .inl ⟨t,(left h a none).mpr u⟩
    · refine .inr ⟨s.inv.heap r,(left h a (some (s.inv.heap r))).mpr ?_,
        (right (s.inv.heap r) a z).mpr ?_⟩ <;> simpa

private theorem rename_branch {f g j l : Cmd Loc} {s : Permutation Loc}
    {ι : Fin n → Loc} (t : Operand e)
    (yes : transports s f g) (no : transports s j l) :
    transports s (branch (e ι) f j) (branch (e (s.loc ∘ ι)) g l) := by
  intro h a z
  simp only [branch,t.permute s ι h]
  cases e ι h with
  | none => exact (none_iff s z).symm
  | some v =>
    cases v with
    | bool b =>
      cases b
      · exact no h a z
      · exact yes h a z
    | _ => exact (none_iff s z).symm

private theorem rename_skip (s : Permutation Loc) : transports s skip skip :=
  fun h _ z => (moved s z h).symm

private theorem rename_alloc (d : Operand p) (u : Operand e)
    (s : Permutation Loc) (ι : Fin n → Loc) :
    transports s (alloc (p ι) (e ι)) (alloc (p (s.loc ∘ ι)) (e (s.loc ∘ ι))) := by
  intro h a z
  simp only [alloc,u.permute s ι h,slot_rename d s ι h]
  cases e ι h with
  | none => exact (none_iff s z).symm
  | some w =>
    cases slot (p ι) h with
    | none => exact (none_iff s z).symm
    | some q =>
      simp only [Option.map_some]
      constructor
      · rintro ⟨b,t,rfl⟩
        exact ⟨s.loc b,(s.offers a h b).mpr t,by simp [s.put]⟩
      · rintro ⟨b,t,m⟩
        refine ⟨s.back b,(s.offers a h _).mp (by simpa), (moved s _ _).mp ?_⟩
        simpa only [s.put,Option.map_some,Permutation.act,Permutation.loc_back] using m

/-- Equivariance is a consequence of the common construction. It
includes every successful heap, every possible fault and divergence. -/
theorem Source.permute (u : Source c) (s : Permutation Loc) (ι : Fin n → Loc) :
    ∀ h a z, c ι h a z ↔ c (s.loc ∘ ι) (s.heap h) (s.policy a) (z.map s.heap) := by
  change transports s (c ι) (c (s.loc ∘ ι))
  induction u with
  | skip => exact rename_skip s
  | diverge => exact fun _ _ _ => Iff.rfl
  | @store d e l r =>
    intro h a z
    simp only [Cmd.store,r.permute s ι h,slot_rename l s ι h]
    cases e ι h with
    | none => exact (none_iff s z).symm
    | some w =>
      cases slot (d ι) h with
      | none => exact (none_iff s z).symm
      | some q => simpa [s.put] using (moved s z (h.put q (some w))).symm
  | alloc l r => exact rename_alloc l r s ι
  | @free d t =>
    intro h a z
    simp only [Cmd.free,slot_rename t s ι h]
    cases slot (d ι) h with
    | none => exact (none_iff s z).symm
    | some q => simpa [s.put] using (moved s z (h.put q none)).symm
  | seq _ _ l r => exact rename_seq l r
  | choice _ ih => exact fun h a z => exists_congr fun j => ih j h a z
  | branch t _ _ l r => exact rename_branch t l r
  | @loop t k l _ ih =>
    have each (i) : transports s (approx (t ι) (k ι) i)
        (approx (t (s.loc ∘ ι)) (k (s.loc ∘ ι)) i) := by
      induction i with
      | zero => exact fun _ _ _ => Iff.rfl
      | succ _ step => exact rename_branch l (rename_seq ih step) (rename_skip s)
    exact fun h a z => exists_congr fun i => each i h a z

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
