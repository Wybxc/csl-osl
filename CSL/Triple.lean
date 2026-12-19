import CSL.Capability

/-! Triple is semantic validity for an arbitrary computation. No value binder,
no assumption about expressibility, no demand for progress on each row. -/
namespace CSL
noncomputable section

variable {Loc : Type} [InfiniteLoc Loc] {I : Type}

section
variable {D E : Type} {X : Collect Loc (Row Loc D)}
  {r : Cap Loc D} {s : Cap Loc E} {c : Comp Loc D E}
  {P P' : Ctx Loc D} {Q Q' : Ctx Loc E}

abbrev Sees (X : Collect Loc (Row Loc D)) (r : Cap Loc D) := Represents (observe X) r

def Triple (P : Ctx Loc D) (c : Comp Loc D E) (Q : Ctx Loc E) :=
  ∀ X : Collect Loc (Row Loc D), Sat (observe X) P → Sat (observe (extend c X)) Q

theorem seen (h : Sees X r) {a : Allocator Loc} {x : Row Loc D}
    (hx : X a (some x)) : r.has x := (h.mem x).mp ⟨a,hx⟩
theorem origin (h : Sees X r) {x : Row Loc D} (hx : r.has x) :
    ∃ a, X a (some x) := (h.mem x).mpr hx

theorem step {a : Allocator Loc} {y : Row Loc E} :
    extend c X a (some y) ↔ ∃ x, X a (some x) ∧ c x a (some y) :=
  Outcome.normal (X a) (fun x => c x a) y

theorem exit_iff (h : Sees (extend c X) s) (y : Row Loc E) :
    s.has y ↔ ∃ a x, X a (some x) ∧ c x a (some y) := by
  rw [← h.mem]
  exact exists_congr fun _ => step

theorem step_safe (h : Sees (extend c X) s) {a : Allocator Loc}
    {x : Row Loc D} (hx : X a (some x)) : ¬ c x a none :=
  fun e => h.safe ⟨a,(Outcome.fault (X a) (fun t => c t a)).mpr (.inr ⟨x,hx,e⟩)⟩

theorem safe_extend (h : Sees X r)
    (safe : ∀ ⦃a x⦄, X a (some x) → ¬ c x a none) :
    ¬ observe (extend c X) none := by
  rintro ⟨a,bad⟩
  rcases (Outcome.fault (X a) (fun t => c t a)).mp bad with b | ⟨x,hx,b⟩
  · exact h.safe ⟨a,b⟩
  · exact safe hx b

theorem sees_extend (h : Sees X r)
    (safe : ∀ ⦃a x⦄, X a (some x) → ¬ c x a none)
    (cover : ∀ y, s.has y ↔ ∃ a x, X a (some x) ∧ c x a (some y)) :
    Sees (extend c X) s := by
  refine ⟨safe_extend h safe,fun y => ?_⟩
  rw [cover]
  exact exists_congr fun _ => step

end

section
variable {X Y : Collect Loc} {r s : Cap Loc} {c k : Comp Loc}

/-- Useful for tests and for extending a visible group without losing any
original policy/row incidence. It is not used as a replacement for arbitrary X. -/
def spread (r : Cap Loc) : Collect Loc := fun _ z => ∃ x, r.has x ∧ z = some x

theorem spread_sees (r : Cap Loc) : Sees (spread r) r := by
  constructor
  · rintro ⟨_,_,_,e⟩; contradiction
  · intro x; constructor
    · rintro ⟨_,y,h,e⟩; exact (Option.some.inj e).symm ▸ h
    · exact fun hx => ⟨Allocator.allFree,x,hx,rfl⟩

def restrict (X : Collect Loc) (s : Cap Loc) : Collect Loc :=
  fun a z => ∃ x, X a (some x) ∧ s.has x ∧ z = some x

@[simp] theorem restrict_mem (X : Collect Loc) (s : Cap Loc) (a : Allocator Loc) (x : Row Loc) :
    restrict X s a (some x) ↔ X a (some x) ∧ s.has x := by
  simp [restrict]

theorem restrict_sees (h : Sees X r) (sub : s ≤ r) : Sees (restrict X s) s := by
  constructor
  · rintro ⟨_,_,_,_,e⟩; contradiction
  · intro x; constructor
    · rintro ⟨a,ha⟩; exact ((restrict_mem ..).mp ha).2
    · intro hx
      obtain ⟨a,ha⟩ := origin h (sub hx)
      exact ⟨a,(restrict_mem ..).mpr ⟨ha,hx⟩⟩

def SubRuns (X Y : Collect Loc) := ∀ ⦃a x⦄, X a (some x) → Y a (some x)

theorem restrict_sub (X : Collect Loc) (s : Cap Loc) : SubRuns (restrict X s) X :=
  fun _ _ h => ((restrict_mem ..).mp h).1

theorem sub_spread (h : Sees X r) (sub : r ≤ s) : SubRuns X (spread s) :=
  fun _ x hx => ⟨x,sub (seen h hx),rfl⟩

theorem Below.exits (le : Below c k) (sub : SubRuns X Y) (hr : Sees (extend c X) r)
    (hs : Sees (extend k Y) s) : r ≤ s := by
  intro y hy
  obtain ⟨a,x,hx,u⟩ := (exit_iff hr y).mp hy
  exact (exit_iff hs y).mpr ⟨a,x,sub hx,le x a _ u⟩

theorem exits_mono (sub : SubRuns X Y) (hr : Sees (extend c X) r)
    (hs : Sees (extend c Y) s) : r ≤ s := (Below.refl c).exits sub hr hs

end

section
variable {D E : Type} {X : Collect Loc (Row Loc D)}
  {r : Cap Loc D} {s : Cap Loc E} {c : Comp Loc D E}
  {P P' : Ctx Loc D} {Q Q' : Ctx Loc E}

theorem Triple.run (t : Triple P c Q) (h : Sees X r) (p : P r) :
    ∃ s, Sees (extend c X) s ∧ Q s := t X ⟨r,h,p⟩

theorem Triple.consequence (t : Triple P c Q) (pre : P' ⊢ᶜ P) (post : Q ⊢ᶜ Q') :
    Triple P' c Q' := by
  rintro X ⟨r,h,p⟩
  obtain ⟨s,k,q⟩ := t.run h (pre p)
  exact ⟨s,k,post q⟩

theorem Triple.weaken (t : Triple P c Q) (post : Q ⊢ᶜ Q') : Triple P c Q' :=
  t.consequence (fun _ p => p) post
theorem Triple.strengthen (t : Triple P c Q) (pre : P' ⊢ᶜ P) : Triple P' c Q :=
  t.consequence pre (fun _ q => q)

theorem Triple.bind {G : Type} {k : Comp Loc E G} {R : Ctx Loc G}
    (t : Triple P c Q) (u : Triple Q k R) : Triple P (c ;; k) R := by
  intro X h
  rw [extend_seq]
  exact u _ (t X h)

theorem Triple.both {R : Ctx Loc E} (t : Triple P c Q) (u : Triple P c R) : Triple P c (Both Q R) := by
  intro X h
  obtain ⟨s,k,q⟩ := t X h
  exact ⟨s,k,q,(sat_iff k _).mp (u X h)⟩

theorem Triple.alt {A : I → Ctx Loc D} (t : ∀ i, Triple (A i) c Q) :
    Triple (Alt A) c Q := by
  rintro X ⟨r,h,i,p⟩
  exact (t i).run h p

theorem Triple.allOf [Nonempty I] {B : I → Ctx Loc E} (t : ∀ i, Triple P c (B i)) :
    Triple P c (AllOf B) := by
  intro X h
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨s,k,_⟩ := t i X h
  exact ⟨s,k,fun j => (sat_iff k _).mp (t j X h)⟩

/-- Deterministic on the precondition. The postcondition sees the direct image. -/
theorem Triple.image (f : Row Loc D → Row Loc E)
    (eval : ∀ ⦃r⦄, P r → ∀ ⦃x⦄, r.has x → ∀ a z, c x a z ↔ z = some (f x))
    (post : ∀ ⦃r⦄, P r → Q (r.image f)) : Triple P c Q := by
  rintro X ⟨r,h,p⟩
  refine ⟨_,sees_extend h ?_ ?_,post p⟩
  · intro a x hx bad
    cases (eval p (seen h hx) a none).mp bad
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha⟩ := origin h hx
      exact ⟨a,x,ha,(eval p hx a _).mpr rfl⟩
    · rintro ⟨a,x,hx,b⟩
      exact ⟨x,seen h hx,Option.some.inj ((eval p (seen h hx) a _).mp b)⟩

theorem Triple.ret (e : D → E)
    (post : ∀ ⦃r⦄, P r → Q (r.image fun x => (e x.1,x.2))) :
    Triple P (CSL.ret e) Q :=
  Triple.image _ (fun _ _ _ _ _ _ => Iff.rfl) post

theorem Triple.identity (P : Ctx Loc D) : Triple P (CSL.ret id) P := by
  apply Triple.ret
  intro r p
  have e : r.image (fun x => (id x.1, x.2)) = r := by
    ext x; simp [Group.image]
  rw [e]; exact p

/-- Convenient sufficient rule for a total primitive. General triples need
only collective progress, as witnessed by the later examples. -/
theorem Triple.each {p : D → HProp Loc} {q : E → HProp Loc}
    (eval : ∀ x, row p x → ∀ a, (¬ c x a none) ∧ (∃ y, c x a (some y)) ∧
      ∀ y, c x a (some y) → row q y) : Triple (Upper (Atom p)) c (Upper (Atom q)) := by
  rintro X ⟨r,h,hp⟩
  have hp := upper_atom.mp hp
  let out : Row Loc E → Prop := fun y => ∃ a x, X a (some x) ∧ c x a (some y)
  have live : ∃ y, out y := by
    obtain ⟨x,u⟩ := r.live
    obtain ⟨a,hx⟩ := origin h u
    obtain ⟨y,hy⟩ := (eval x (hp u) a).2.1
    exact ⟨y,a,x,hx,hy⟩
  refine ⟨⟨out,live⟩,sees_extend h (fun a x hx => (eval x (hp (seen h hx)) a).1)
    (fun _ => Iff.rfl),upper_atom.mpr ?_⟩
  rintro y ⟨a,x,hx,hy⟩
  exact (eval x (hp (seen h hx)) a).2.2 y hy

end
end
end CSL
