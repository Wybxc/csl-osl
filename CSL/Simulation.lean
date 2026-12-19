import CSL.Computation

namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c k : Comp Loc}

def attach (x : Row Loc) (f : Heap Loc) : Row Loc := (x.1, x.2.join f)

theorem seq_single {S : Type} {c : Comp Loc S} {x y : S} {a : Allocator Loc}
    (k : Comp Loc S) (e : ∀ z, c x a z ↔ z = some y) (z) :
    (c ;; k) x a z ↔ k y a z := by
  change (c x a >>= fun w => k w a) z ↔ _
  simp only [Outcome.bind_mem,e,reduceCtorEq,and_false,false_or,Option.some.injEq,exists_eq_left]

theorem seq_normal {S : Type} {c k : Comp Loc S} {x y : S} {a : Allocator Loc} :
    (c ;; k) x a (some y) ↔ ∃ t, c x a (some t) ∧ k t a (some y) :=
  Outcome.normal (c x a) (fun t => k t a) y
theorem seq_fault {S : Type} {c k : Comp Loc S} {x : S} {a : Allocator Loc} :
    (c ;; k) x a none ↔ c x a none ∨ ∃ t, c x a (some t) ∧ k t a none :=
  Outcome.fault (c x a) (fun t => k t a)

/-- A forward simulation (including disjointness) and coverage of *every*
global outcome, including the obligation to rule out a global fault. -/
def Images (f : Heap Loc) (L G : Outcome (Row Loc)) :=
  (∀ ⦃y⦄, L (some y) → y.2.disj f ∧ G (some (attach y f))) ∧
  (∀ ⦃z⦄, G z → ∃ y, L (some y) ∧ z = some (attach y f))

theorem Images.safe {f : Heap Loc} {L G : Outcome (Row Loc)} (m : Images f L G) :
    ¬ G none := by
  intro h; obtain ⟨_, _, e⟩ := m.2 h; contradiction

def Simulates (c : Comp Loc) :=
  ∀ (a : Allocator Loc) (x : Row Loc) (f : Heap Loc), x.2.disj f → ¬ c x (a.down f) none →
    Images f (c x (a.down f)) (c (attach x f) a)

private theorem access_sim (p : Value Loc) (op : Value Loc → Value Loc × Option (Value Loc)) :
    Simulates (access p op) := by
  rintro a ⟨v,h⟩ f d safe
  change h.disj f at d
  have hp : ∃ q, p = Value.loc q := by
    apply Classical.byContradiction; intro bad
    exact safe ((access_invalid bad ..).mpr rfl)
  obtain ⟨q,rfl⟩ := hp
  cases e : h.get q with
  | none => exact False.elim (safe ((access_missing e ..).mpr rfl))
  | some w =>
    have freeF := (d q).resolve_left (by simp [e])
    have j : (h.join f).get q = some w := Heap.join_owned e
    simp only [Images, attach, access_hit e, access_hit j, Option.some.injEq,
      Heap.put_join freeF]
    constructor
    · rintro _ rfl; exact ⟨d.put freeF _, rfl⟩
    · rintro _ rfl; exact ⟨_, rfl, rfl⟩

private theorem alloc_sim (w : Value Loc) : Simulates (alloc w) := by
  intro a x f d _
  simp only [Images, alloc, attach, a.down_offers d, Option.some.injEq]
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    have clear := ((Heap.join_none ..).mp (a.clear hp)).2
    exact ⟨d.put clear _, p, hp, Prod.ext rfl (Heap.put_join clear _).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    have clear := ((Heap.join_none ..).mp (a.clear hp)).2
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    simp [Heap.put_join clear]

theorem Simulates.seq (hc : Simulates c) (hk : Simulates k) : Simulates (c ;; k) := by
  intro a x f d safe
  have mc := hc a x f d (fun e => safe (seq_fault.mpr (.inl e)))
  have next (t) (u : c x (a.down f) (some t)) :=
    hk a t f (mc.1 u).1 (fun e => safe (seq_fault.mpr (.inr ⟨t,u,e⟩)))
  constructor
  · intro y hy
    obtain ⟨t, u, v⟩ := seq_normal.mp hy
    obtain ⟨dy, g⟩ := (next t u).1 v
    exact ⟨dy, seq_normal.mpr ⟨_, (mc.1 u).2, g⟩⟩
  · intro z hz
    rcases (Outcome.bind_mem (c (attach x f) a) (fun t => k t a) z).mp hz with
      ⟨_, bad⟩ | ⟨t, u, v⟩
    · exact False.elim (mc.safe bad)
    · obtain ⟨s, hs, e⟩ := mc.2 u
      cases Option.some.inj e
      obtain ⟨y, hy, eq⟩ := (next s hs).2 v
      exact ⟨y, seq_normal.mpr ⟨s,hs,hy⟩, eq⟩

/-- This induction has no progress premise, even for an entire empty branch. -/
theorem Prog.simulates (hc : Prog c) : Simulates c := by
  induction hc with
  | bottom =>
    intro _ _ _ _ _
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  | ret e =>
    intro _ x f d _
    change Images f (pure (e x.1, x.2)) (pure (e x.1, x.2.join f))
    simp only [Images, Outcome.ret, Option.some.injEq]
    constructor
    · rintro _ rfl; exact ⟨d, rfl⟩
    · rintro _ rfl; exact ⟨_,rfl,rfl⟩
  | alloc w => exact alloc_sim w
  | read p => exact access_sim p _
  | write p w => exact access_sim p _
  | free p => exact access_sim p _
  | seq _ _ ih ik => exact ih.seq ik
  | input _ ih => exact fun a x f d s => ih x.1 a x f d s
  | choice _ ih =>
    intro a x f d safe
    have m i := ih i a x f d (fun e => safe ⟨i,e⟩)
    constructor
    · rintro y ⟨i, hi⟩
      exact ⟨((m i).1 hi).1, i, ((m i).1 hi).2⟩
    · rintro z ⟨i, hi⟩
      obtain ⟨y, hy, eq⟩ := (m i).2 hi
      exact ⟨y, ⟨i, hy⟩, eq⟩

theorem Prog.local_map (hc : Prog c) (a : Allocator Loc) (x : Row Loc) (f : Heap Loc)
    (d : x.2.disj f) (s : ¬ c x (a.down f) none) :
    c (attach x f) a = (fun y => attach y f) <$> c x (a.down f) := by
  have m := hc.simulates a x f d s
  change _ = (c x (a.down f) >>= fun y => pure (attach y f))
  funext z; apply propext
  simp only [Outcome.bind_mem, Outcome.ret, s, and_false, false_or]
  exact ⟨fun hz => m.2 hz, by rintro ⟨y,hy,rfl⟩; exact (m.1 hy).2⟩

/-- Negative control: a perfectly good Kleisli arrow that cannot be generated. -/
theorem clear_not_prog (p : Loc) (w : Value Loc) :
    ¬ Prog (Loc := Loc) (fun x => pure (x.1, Heap.emp)) := by
  intro hc
  have m := hc.simulates Allocator.allFree (w,.emp) (.cell p w)
    (Heap.emp_disj _) (by change ¬ (none = some _); simp)
  have e : some (attach (w,Heap.emp) (Heap.cell p w)) = some (w,Heap.emp) :=
    (m.1 (y := (w,Heap.emp)) rfl).2
  have bad := congrArg (fun y : Row Loc => y.2.get p) (Option.some.inj e)
  simp [attach] at bad
end
end CSL
