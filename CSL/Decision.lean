import CSL.Batch
import CSL.Receipt

/-! A receipt client saves only the request and the second field.
The first field may be any value. A malformed reply still faults. -/
namespace CSL
noncomputable section
open HeapLang
variable {Loc : Type} [InfiniteLoc Loc] {P : Ctx Loc} {F : HProp Loc}
  {D : Value Loc → Prop} {c g : Comp Loc}

/-- A check that returns its input value can be removed from an
acceptance test if it cannot hide a row by divergence or repair a
violation of the watched heap property. It may fault. -/
theorem Triple.before_echo
    (t : Triple P (c ;; g) (Resource F (Atom fun v f => D v ∧ emp f)))
    (total : ∀ x a, ∃ z, g x a z)
    (echo : ∀ x a y, g x a (some y) → y.1 = x.1 ∧ (F y.2 → F x.2)) :
    Triple P c (Resource F (Atom fun v f => D v ∧ emp f)) := by
  intro X pre
  obtain ⟨r,m,_⟩ := t.reach X pre
  obtain ⟨s,h,post⟩ := t X pre
  rw [extend_seq] at h
  obtain ⟨all,each⟩ := resource_values.mp post
  refine ⟨r,m,resource_values.mpr ⟨?_,?_⟩⟩
  · intro x z
    obtain ⟨a,b⟩ := origin m z
    obtain ⟨_|y,k⟩ := total x a
    · exact (step_safe h b k).elim
    obtain ⟨d,f⟩ := all y ((exit_iff h y).mpr ⟨a,x,b,k⟩)
    obtain ⟨e,u⟩ := echo x a y k
    exact ⟨e ▸ d,u f⟩
  · intro v d
    obtain ⟨l,t⟩ := each v d
    obtain ⟨a,⟨u,f⟩,z,k⟩ := (exit_iff h _).mp t
    have eq : v = u := (echo _ a _ k).1
    subst v
    exact ⟨f,seen m z⟩

namespace Receipt
variable {j p : Loc} {s : Var → Expr Loc}

/-- The observable call includes the projection. -/
def decision (k : Var → Expr Loc) (x : Var) : Expr Loc :=
  [heap| Snd {invoke k (var x)}]

/-- The last operation stores exactly the entry passed to it. -/
def writeBack (j : Loc) : Comp Loc :=
  withParam (fun p x => [heap| p <- x ;; !p]) (.loc j)

theorem writeBack_code (j : Loc) :
    writeBack j = input fun v => CSL.write (.loc j) v ;; CSL.read (.loc j) := by
  funext x
  change (Raw.letIn (Raw.store (Raw.val (.loc j)) (Raw.val x.1))
    fun _ => Raw.load (Raw.val (.loc j))).run x = _
  rw [Raw.seq_run,Raw.store_val,Raw.load_val]; rfl

theorem decision_code (s : Var → Expr Loc) :
    fromInput (decision s) = fromInput s ;; fromInput (fun x => [heap| Snd x]) := by
  funext ⟨v,h⟩
  change (Raw.project false (Raw.call (fromInput s) (fromInput_prog s) (Raw.val v))).run (v,h) = _
  rw [Raw.project,Raw.let_run,Raw.call_val]
  have proj : fromInput (Loc := Loc) (fun x => [heap| Snd x]) =
      input (fun v => (match v with
        | .pair _ y => Raw.val y
        | _ => Raw.fault).run) := by
    funext x
    change (Raw.project false (Raw.val x.1)).run x = _
    rw [Raw.project,Raw.let_val]
    cases x with
    | mk i f => cases i <;> rfl
  rw [proj]; rfl

theorem submit_eq (s : Var → Expr Loc) (j : Loc) :
    submit (fromInput s) j =
      fromInput (fun x => [heap| (x,{decision s x})]) ;; writeBack j := by
  rw [fromInput_pair,decision_code,writeBack_code]
  funext ⟨i,h⟩
  change (fromInput s ;; record j i) (i,h) =
    (((fromInput s ;; fromInput (fun x => [heap| Snd x])) ;; ret (.pair i)) ;;
      input fun v => CSL.write (.loc j) v ;; CSL.read (.loc j)) (i,h)
  simp only [seq_assoc]
  have e : record j i = fromInput (fun x => [heap| Snd x]) ;;
      (ret (.pair i) ;; input fun v => CSL.write (.loc j) v ;; CSL.read (.loc j)) := by
    funext x
    change (Raw.letIn (Raw.store (Raw.val (.loc j))
      (Raw.binary Value.pair (Raw.val i) (Raw.project false (Raw.val x.1)))) fun _ =>
        Raw.load (Raw.val (.loc j))).run x = _
    simp only [Raw.store,Raw.binary,Raw.let_val,Raw.let_run,
      Raw.call_val,Raw.load_val,seq_assoc]
    rfl
  rw [e]

theorem writeBack_eval (j : Loc) (v : Value Loc) (h : Heap Loc) (a : Allocator Loc) (z) :
    writeBack j (v,h) a z ↔
      z = match h.get j with
        | none => none
        | some _ => some (v,h.put j (some v)) := by
  rw [writeBack_code]
  change (CSL.write (.loc j) v ;; CSL.read (.loc j)) (v,h) a z ↔ _
  cases e : h.get j with
  | none => simp [seq,extend_apply,Outcome.bind_mem,CSL.write,access_missing e]
  | some w =>
    have set (t) : CSL.write (.loc j) v (v,h) a t ↔
        t = some (.unit,h.put j (some v)) := access_hit e _ _ _ _
    rw [seq_single _ set,read_hit (Heap.get_put ..)]

/-- A single common vacancy, an exact group of requests and the
observed relation suffice. The first field is never constrained. -/
theorem recover_decisions (ne : p ≠ j) {A : Value Loc → Prop}
    (fixed : ∀ i, A i → ∀ s : Renaming Loc, s.act i = i)
    (pre : P ⊢ᶜ Resource (fun h => h.get p = none) (Atom fun i g => A i ∧ emp g))
    (sat : ∃ r, P r)
    (test : Triple P (submit (fromInput s) j) (Resource (fun h => h.get p = none)
      (Atom fun z g => (∃ i b, A i ∧ z = .pair i (.bool b)) ∧ emp g))) :
    ∀ i, A i → Triple (AtRow (i,Heap.emp)) (fromInput (decision s))
      (Atom fun v g => (∃ b, v = .bool b) ∧ emp g) := by
  rw [submit_eq] at test
  have prefixTest := test.before_echo (by
    rintro ⟨v,h⟩ a
    exact ⟨_,(writeBack_eval j v h a _).mpr rfl⟩) (by
      rintro ⟨v,h⟩ a y out
      rw [writeBack_eval] at out
      cases e : h.get j <;> rw [e] at out
      · contradiction
      cases Option.some.inj out
      exact ⟨rfl,fun m => (Heap.get_other h _ ne).symm.trans m⟩)
  apply (batch_triples_iff (decision s) (D := fun _ v => ∃ b, v = .bool b)
    fixed (by rintro _ _ _ ⟨_,rfl⟩ _; rfl) (fun _ _ => ⟨_,true,rfl⟩)
    (p := p) (fun _ m => m) pre sat).mp
  apply prefixTest.weaken
  intro r m
  obtain ⟨all,each⟩ := resource_values.mp m
  apply resource_values.mpr
  constructor
  · intro x u
    obtain ⟨⟨i,b,d,e⟩,f⟩ := all x u
    exact ⟨⟨i,_,d,⟨b,rfl⟩,e⟩,f⟩
  · rintro _ ⟨i,_,d,⟨b,rfl⟩,rfl⟩
    exact each _ ⟨i,b,d,rfl⟩


/-- The exact projected contract determines each write, even in
contexts that share the same strategy across multiple invocations. -/
theorem submit_at {v old : Value Loc} {h : Heap Loc} (owned : h.get j = some old)
    (t : Triple (AtRow (v,Heap.emp)) (fromInput (decision s))
      (Atom fun w g => (∃ b, w = .bool b) ∧ emp g))
    (a : Allocator Loc) (z) :
    submit (fromInput s) j (v,h) a z ↔
      ∃ b, z = some (.pair v (.bool b), h.put j (some (.pair v (.bool b)))) := by
  rw [submit_eq,seq,extend_apply,Outcome.bind_mem]
  have eq := (fromInput_prog (decision s)).answers_frame t.at_answers h a
  constructor
  · rintro (⟨_,bad⟩|⟨x,m,out⟩)
    · obtain ⟨_,_,e⟩ := (eq none).mp ((pair_fault ..).mp bad); contradiction
    obtain ⟨u,k,rfl⟩ := (pair_exit ..).mp m
    obtain ⟨_,⟨b,rfl⟩,l⟩ := (eq _).mp k
    cases Option.some.inj l
    exact ⟨b,by simpa [writeBack_eval,owned] using out⟩
  · rintro ⟨b,rfl⟩
    refine .inr ⟨(.pair v (.bool b),h),(pair_exit ..).mpr
      ⟨(.bool b,h),(eq _).mpr ⟨_,⟨b,rfl⟩,rfl⟩,rfl⟩,?_⟩
    simp [writeBack_eval,owned]

/-- Recover the full ledger postcondition by framing just the two
projected decisions, with no premises for the first component. -/
theorem log_decisions (j : Loc) (old : Value Loc) (n : Nat)
    (t : Triple (AtRow (request n,Heap.emp)) (fromInput (decision s))
      (Atom fun v g => (∃ b, v = .bool b) ∧ emp g)) :
    Triple (AtRow (before j old n)) (submit (fromInput s) j) (logged j n) := by
  have eq : logged j n = Atom (fun v h => (∃ b, v = entry n b) ∧ h = Heap.cell j v) := by
    funext r; apply propext
    apply forall_congr'; intro y; apply iff_congr Iff.rfl
    constructor
    · change y = after j n true ∨ y = after j n false → _
      rintro (rfl|rfl)
      · exact ⟨⟨true,rfl⟩,rfl⟩
      · exact ⟨⟨false,rfl⟩,rfl⟩
    · rintro ⟨⟨b,e⟩,d⟩
      have u : y = after j n b := Prod.ext e (d.trans (congrArg _ e))
      cases b
      · exact .inr u
      · exact .inl u
  rw [eq]
  apply Triple.of_answers ⟨_,true,rfl⟩
  intro a z
  rw [before,submit_at (Heap.get_cell j old) t]
  simp only [Heap.cell,Heap.put_put,request,entry]
  constructor
  · rintro ⟨b,rfl⟩; exact ⟨_,⟨b,rfl⟩,rfl⟩
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩; exact ⟨b,rfl⟩

end Receipt
end
end CSL
