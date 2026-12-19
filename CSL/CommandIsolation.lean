import CSL.CommandReachable

/-! An exact condition for attaching a disjoint heap to *all* source
commands, even when local execution can fault. The local allocator is
still the downwards transformation. No independence of allocations is
assumed or implied. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {ι : Fin n → Loc}
  {h f : Heap Loc} {p q : Loc} {d e : (Fin n → Loc) → Expr Loc}
  {c : (Fin n → Loc) → Cmd Loc} {k l : Cmd Loc}

private def apart (ι : Fin n → Loc) (f h : Heap Loc) :=
  h.disj f ∧ ∀ q, Reachable ι h q → f.get q = none

private theorem read_same (u : Operand e) (a : apart ι f h) :
    e ι (h.join f) = e ι h := by
  symm
  apply u.agree
  intro p r
  change h.get p = (h.get p).or (f.get p)
  rw [a.2 p r]; cases h.get p <;> rfl

private theorem slot_same (u : Operand e) (a : apart ι f h) :
    slot (e ι) (h.join f) = slot (e ι) h := by
  simp only [slot,read_same u a]
  cases t : e ι h with
  | none => rfl
  | some v =>
    cases v with
    | loc p =>
      have free := a.2 p (reachable_iff.mpr ⟨e,u,t⟩)
      have eq : (h.join f).get p = h.get p := by
        change (h.get p).or (f.get p) = h.get p
        rw [free]; cases h.get p <;> rfl
      simp [eq]
    | _ => rfl

private theorem slot_clear (u : Operand e) (a : apart ι f h)
    (m : slot (e ι) h = some p) : f.get p = none := by
  cases t : e ι h with
  | none => simp [slot,t] at m
  | some v =>
    cases v with
    | loc q =>
      cases k : h.get q with
      | none => simp [slot,t,k] at m
      | some _ =>
        have eq : q = p := by simpa [slot,t,k] using m
        exact eq ▸ a.2 q (reachable_iff.mpr ⟨e,u,t⟩)
    | _ => simp [slot,t] at m

private def frames (ι : Fin n → Loc) (f : Heap Loc) (k : Cmd Loc) :=
  ∀ h a, apart ι f h →
    (∀ g, k h (a.down f) (some g) → apart ι f g) ∧
    k (h.join f) a = (fun g => g.join f) <$> k h (a.down f)

private theorem bind_join (f : Heap Loc) (m : Outcome (Heap Loc))
    (j k : Heap Loc → Outcome (Heap Loc))
    (t : ∀ g, m (some g) → k (g.join f) = (fun x => x.join f) <$> j g) :
    (((fun x => x.join f) <$> m) >>= k) = (fun x => x.join f) <$> (m >>= j) := by
  let add := fun g : Heap Loc => (pure (g.join f) : Outcome (Heap Loc))
  change (m >>= add >>= k) = ((m >>= j) >>= add)
  rw [bind_assoc, bind_assoc]
  funext z; apply propext
  rw [Outcome.bind_mem, Outcome.bind_mem]
  apply or_congr Iff.rfl
  apply exists_congr
  intro g
  apply and_congr_right
  intro w
  change ((pure (g.join f) : Outcome (Heap Loc)) >>= k) z ↔ (j g >>= add) z
  rw [pure_bind,t _ w]
  rfl

private theorem frames_seq (u : frames ι f k) (v : frames ι f l) :
    frames ι f (k ;; l) := by
  intro h a t
  obtain ⟨post,eq⟩ := u h a t
  constructor
  · intro g run
    obtain ⟨x,d,s⟩ := seq_normal.mp run
    exact (v x a (post x d)).1 g s
  · simp only [seq,extend_apply,eq]
    exact bind_join f (k h (a.down f)) (fun x => l x (a.down f)) (fun x => l x a)
      (fun x w => (v x a (post x w)).2)

private theorem frames_choice {I : Type} {cs : I → Cmd Loc}
    (u : ∀ i, frames ι f (cs i)) : frames ι f (choice cs) := by
  intro h a t
  constructor
  · rintro g ⟨i,w⟩
    exact (u i h a t).1 g w
  · funext z; apply propext
    change (∃ i, cs i (h.join f) a z) ↔
      (choice cs h (a.down f) >>= fun g => pure (g.join f)) z
    simp only [fun i => (u i h a t).2]
    change (∃ i, (cs i h (a.down f) >>= fun g => pure (g.join f)) z) ↔ _
    simp only [Outcome.bind_mem,choice]
    constructor
    · rintro ⟨i,⟨m,r⟩|⟨x,s,r⟩⟩
      · exact .inl ⟨m,i,r⟩
      · exact .inr ⟨x,⟨i,s⟩,r⟩
    · rintro (⟨m,i,r⟩|⟨x,⟨i,s⟩,r⟩)
      · exact ⟨i,.inl ⟨m,r⟩⟩
      · exact ⟨i,.inr ⟨x,s,r⟩⟩

private theorem frames_fault (f : Heap Loc) (ι : Fin n → Loc) :
    let fault : Outcome (Heap Loc) := fun z => z = none
    (∀ g, fault (some g) → apart ι f g) ∧ fault = (fun g => g.join f) <$> fault := by
  intro fault
  refine ⟨fun _ e => by contradiction,?_⟩
  funext z; apply propext
  change fault z ↔ (fault >>= fun g => pure (g.join f)) z
  rw [Outcome.bind_mem]
  simp [fault]

private theorem frames_step (f h : Heap Loc) (ι : Fin n → Loc) (s : apart ι f h) :
    (∀ g, some g = some h → apart ι f g) ∧
    (pure (h.join f) : Outcome (Heap Loc)) =
      ((pure h : Outcome (Heap Loc)) >>= fun g => pure (g.join f)) :=
  ⟨by rintro _ e; cases Option.some.inj e; exact s, by rw [pure_bind]⟩

private theorem frames_branch (t : Operand e) (u : frames ι f k) (v : frames ι f l) :
    frames ι f (branch (e ι) k l) := by
  intro h a s
  simp only [branch,read_same t s]
  cases e ι h with
  | none => exact frames_fault f ι
  | some w =>
    cases w with
    | bool b =>
      cases b
      · exact v h a s
      · exact u h a s
    | _ => exact frames_fault f ι

private theorem frames_store (x : Operand d) (u : Operand e) :
    frames ι f (store (d ι) (e ι)) := by
  intro h a s
  delta store
  simp only [read_same u s,slot_same x s]
  cases read : e ι h with
  | none => exact frames_fault f ι
  | some v =>
    cases used : slot (d ι) h with
    | none => exact frames_fault f ι
    | some p =>
      have clear := slot_clear x s used
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Heap.put_join clear]
      refine frames_step _ _ _ ⟨s.1.put clear _, fun q r => s.2 q (r.put ?_)⟩
      intro b t
      exact reachable_iff.mpr ⟨e,u,read.trans t⟩

private theorem frames_free (x : Operand d) : frames ι f (free (d ι)) := by
  intro h a s
  delta free
  simp only [slot_same x s]
  cases used : slot (d ι) h with
  | none => exact frames_fault f ι
  | some p =>
    have clear := slot_clear x s used
    simp only [Option.map_some,Heap.put_join clear]
    exact frames_step _ _ _ ⟨s.1.put clear _, fun q r => s.2 q (r.put (by simp))⟩

private theorem frames_alloc (x : Operand d) (u : Operand e) :
    frames ι f (alloc (d ι) (e ι)) := by
  intro h a s
  delta alloc
  simp only [read_same u s,slot_same x s,a.down_offers s.1]
  cases read : e ι h with
  | none => exact frames_fault f ι
  | some v =>
    cases used : slot (d ι) h with
    | none => exact frames_fault f ι
    | some p =>
      have clear := slot_clear x s used
      have fresh b (w : a.offers (h.join f) b) := ((Heap.join_none ..).mp (a.clear w)).2
      constructor
      · rintro g ⟨b,w,t⟩
        cases Option.some.inj t
        refine ⟨(s.1.put (fresh b w) _).put clear _,?_⟩
        intro q r
        rcases r.alloc (fun l m => reachable_iff.mpr ⟨e,u,read.trans (congrArg some m)⟩) with i|rfl
        · exact s.2 _ i
        · exact fresh _ w
      · funext z; apply propext
        change _ ↔ (z = none ∧ ∃ b, a.offers (h.join f) b ∧ none = some
          ((h.put b (some v)).put p (some (.loc b)))) ∨
          ∃ g, (∃ b, a.offers (h.join f) b ∧ some g = some
            ((h.put b (some v)).put p (some (.loc b)))) ∧ z = some (g.join f)
        constructor
        · rintro ⟨b,w,rfl⟩
          exact .inr ⟨_,⟨b,w,rfl⟩,by rw [Heap.put_join (fresh b w),Heap.put_join clear]⟩
        · rintro (⟨_,_,_,t⟩|⟨_,⟨b,w,t⟩,rfl⟩)
          · contradiction
          · cases Option.some.inj t
            exact ⟨b,w,by rw [Heap.put_join (fresh b w),Heap.put_join clear]⟩

private theorem frames_diverge : frames ι f diverge := by
  intro h a _
  refine ⟨fun _ e => e.elim,?_⟩
  funext z; apply propext
  change False ↔ (diverge h (a.down f) >>= fun g => pure (g.join f)) z
  rw [Outcome.bind_mem]
  simp [diverge]

private theorem source_frames (u : Source c) : frames ι f (c ι) := by
  induction u with
  | «skip» => exact fun h _ s => frames_step f h ι s
  | diverge => exact frames_diverge
  | store x v => exact frames_store x v
  | alloc x v => exact frames_alloc x v
  | free x => exact frames_free x
  | seq _ _ l r => exact frames_seq l r
  | choice _ ih => exact frames_choice ih
  | branch d _ _ y n => exact frames_branch d y n
  | @loop test body d _ ih =>
    apply frames_choice
    intro j
    induction j with
    | zero => exact frames_diverge
    | succ _ looped =>
      exact frames_branch d (frames_seq ih looped) (fun h _ s => frames_step f h ι s)

/-- No local safety premise. The condition on the initial reachable
addresses is itself preserved on every normal exit. -/
theorem Source.frame_all (u : Source c) (a : Allocator Loc) (d : h.disj f)
    (closed : ∀ p, Reachable ι h p → f.get p = none) :
    (∀ g, c ι h (a.down f) (some g) → g.disj f ∧ ∀ p, Reachable ι g p → f.get p = none) ∧
    c ι (h.join f) a = (fun g => g.join f) <$> c ι h (a.down f) :=
  source_frames u h a ⟨d,closed⟩

/-- The condition is necessary for a guarantee uniform over source
commands, even at a single fixed policy. Freeing a reachable address
in the added heap distinguishes an unowned local cell from a live one. -/
theorem frame_all_iff (a : Allocator Loc) (d : h.disj f) :
    (∀ c : (Fin n → Loc) → Cmd Loc, Source c →
      c ι (h.join f) a = (fun g => g.join f) <$> c ι h (a.down f)) ↔
      ∀ p, Reachable ι h p → f.get p = none := by
  constructor
  · intro all p r
    cases u : f.get p with
    | none => rfl
    | some w =>
      have absent := (d p).resolve_right (by simp [u])
      have present : (h.join f).get p = some w := by
        change (h.get p).or (f.get p) = _
        rw [absent,u]; rfl
      obtain ⟨b,t,q⟩ := reachable_iff.mp r
      have whole := (t.readOnly ι).frame d q
      have eq := congrFun (all _ (.free t)) none
      change free (b ι) (h.join f) a none =
        (free (b ι) h (a.down f) >>= fun g => pure (g.join f)) none at eq
      rw [Outcome.bind_mem] at eq
      simp [free,slot,q,whole,absent,present] at eq
  · exact fun t _ u => (u.frame_all a d t).2

end
end CSL.Cmd
