import CSL.Rules

/-! What exactly is lost at a public intermediate assertion?
All predicates in this file live in the current semantics. No new
object-language operation or observer of the allocator is introduced. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P Q : Ctx Loc} {f g k : Comp Loc}

/-- Exact set of publicly visible intermediate groups of the first call. -/
def Reach (P : Ctx Loc) (f : Comp Loc) : Ctx Loc := fun r =>
  ∃ X, Sat (observe X) P ∧ Sees (extend f X) r

def HasCut (P : Ctx Loc) (f g : Comp Loc) (Q : Ctx Loc) :=
  ∃ M : Ctx Loc, Triple P f M ∧ Triple M g Q

/-- The second half must be valid also on each *other* indexing of
the same public intermediate set. Only legal, fault-free indexings count. -/
def StableCut (P : Ctx Loc) (f g : Comp Loc) (Q : Ctx Loc) :=
  ∀ X, Sat (observe X) P → ∀ r, Sees (extend f X) r →
    ∀ Y, Sees Y r → Sat (observe (extend g Y)) Q

/-- A valid sequential call has safe, collectively live intermediate results.
The first group need not be live at every index. -/
theorem Triple.reach (t : Triple P (f ;; g) Q) : Triple P f (Reach P f) := by
  intro X p
  obtain ⟨s,h,_⟩ := t X p
  rw [extend_seq] at h
  have safe : ¬ observe (extend f X) none := by
    rintro ⟨a,bad⟩
    exact h.safe ⟨a,(Outcome.fault _ (fun y => g y a)).mpr (.inl bad)⟩
  have live : ∃ y, observe (extend f X) (some y) := by
    obtain ⟨z,hz⟩ := s.live
    obtain ⟨a,y,hy,_⟩ := (exit_iff h z).mp hz
    exact ⟨y,a,hy⟩
  let r : Cap Loc := ⟨_,live⟩
  have u : Sees (extend f X) r := ⟨safe,fun _ => Iff.rfl⟩
  exact ⟨r,u,X,p,u⟩

theorem reach_le {M : Ctx Loc} (a : Triple P f M) : Reach P f ⊢ᶜ M := by
  rintro r ⟨X,p,h⟩
  exact (sat_iff h _).mp (a X p)

/-- Necessary and sufficient, even allowing all set-theoretic Ctx predicates. -/
theorem cut_iff : HasCut P f g Q ↔ Triple P (f ;; g) Q ∧ StableCut P f g Q := by
  constructor
  · rintro ⟨M,a,b⟩
    exact ⟨a.bind b,fun X p r h Y e => b Y ⟨r,e,reach_le a ⟨X,p,h⟩⟩⟩
  · rintro ⟨t,w⟩
    refine ⟨Reach P f,t.reach,?_⟩
    rintro Y ⟨r,e,X,p,h⟩
    exact w X p r h Y e

def Blind (g : Comp Loc) := ∀ x a b, g x a = g x b

/-- Extending by a blind suffix commutes with observing. Faults,
silence and arbitrary sharing of a policy are included. -/
theorem Blind.observe_bind (d : Blind g) (X : Collect Loc) :
    observe (extend g X) = (observe X >>= fun y => g y .allFree) := by
  funext z; apply propext
  rw [Outcome.bind_mem]
  constructor
  · rintro ⟨a,h⟩
    rcases (Outcome.bind_mem ..).mp h with ⟨e,b⟩|⟨x,m,k⟩
    · exact .inl ⟨e,a,b⟩
    · exact .inr ⟨x,⟨a,m⟩,by rw [d x .allFree a]; exact k⟩
  · rintro (⟨e,a,b⟩|⟨x,⟨a,m⟩,k⟩)
    · exact ⟨a,(Outcome.bind_mem ..).mpr (.inl ⟨e,b⟩)⟩
    · exact ⟨a,(Outcome.bind_mem ..).mpr (.inr ⟨x,m,by rw [d x a .allFree]; exact k⟩)⟩

theorem Blind.obs (h : Blind g) {X Y : Collect Loc} {r : Cap Loc}
    (a : Sees X r) (b : Sees Y r) :
    observe (extend g X) = observe (extend g Y) := by
  have e : observe X = observe Y := by
    funext z; apply propext
    cases z with
    | none => exact iff_of_false a.safe b.safe
    | some x => exact (a.mem x).trans (b.mem x).symm
  rw [h.observe_bind,h.observe_bind,e]

theorem Triple.cut_of_blind (t : Triple P (f ;; g) Q) (b : Blind g) :
    HasCut P f g Q := by
  refine cut_iff.mpr ⟨t,?_⟩
  intro X p r h Y e
  rw [← b.obs h e,← extend_seq]
  exact t X p

/-- No assumptions about generated programs in this transfer principle.
Each normal outcome can be replayed as a singleton by the other computation.
The compared first computation must be safe and live per individual call. -/
def Replay (f k : Comp Loc) :=
  ∀ x a, (¬ f x a none) ∧ (∃ y, f x a (some y)) ∧
    ∀ y, f x a (some y) → ∃ b, ∀ z, k x b z ↔ z = some y

def reindex (f k : Comp Loc) (X : Collect Loc) : Collect Loc := fun b z =>
  ∃ x a y, X a (some x) ∧ f x a (some y) ∧ (∀ w, k x b w ↔ w = some y) ∧ z = some x

theorem Triple.replay (t : Triple P k Q) (sim : Replay f k) : Triple P f Q := by
  rintro X ⟨r,h,p⟩
  have a : Sees (reindex f k X) r := by
    constructor
    · rintro ⟨_,_,_,_,_,_,_,e⟩; contradiction
    · intro x; constructor
      · rintro ⟨b,y,u,z,hx,_,_,e⟩
        cases Option.some.inj e; exact seen h hx
      · intro hx
        obtain ⟨u,hu⟩ := origin h hx
        obtain ⟨y,hy⟩ := (sim x u).2.1
        obtain ⟨b,e⟩ := (sim x u).2.2 y hy
        exact ⟨b,x,u,y,hu,hy,e,rfl⟩
  obtain ⟨s,l,q⟩ := t.run a p
  refine ⟨s,sees_extend h (fun u x _ => (sim x u).1) ?_,q⟩
  intro y; rw [exit_iff l]
  constructor
  · rintro ⟨b,x,⟨v,u,z,hx,hz,e,g⟩,hy⟩
    cases Option.some.inj g
    cases Option.some.inj ((e _).mp hy)
    exact ⟨u,x,hx,hz⟩
  · rintro ⟨u,x,hx,hy⟩
    obtain ⟨b,e⟩ := (sim x u).2.2 y hy
    exact ⟨b,x,⟨x,u,y,hx,hy,e,rfl⟩,(e _).mpr rfl⟩

end
end CSL
