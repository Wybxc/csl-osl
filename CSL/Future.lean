import CSL.Witness
import CSL.Extension

/-! Minimal information at an execution boundary for a chosen class of
continuations. Observation means satisfaction of ordinary assertions.
A failure makes every complete assertion false and survives further
composition. It therefore has one common representation, even in the
presence of additional normal results. The operational Outcome is unchanged. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {I : Type}
  {K : Comp Loc → Prop} {X Y : Collect Loc} {m n : Outcome (Row Loc)}

/-- For each allowed suffix keep its whole visible normal image or a
single failure. A family of such tests is a mathematical representation,
not a proposed runtime data structure. -/
def future (K : Comp Loc → Prop) (X : Collect Loc) :
    {k // K k} → Outcome (Row Loc) := fun k z =>
  observe (extend k.val X) none ∨ observe (extend k.val X) z

private theorem sat_normalize (P : Ctx Loc) :
    Sat (fun z => m none ∨ m z) P ↔ Sat m P := by
  constructor
  · rintro ⟨r,h,p⟩
    refine ⟨r,⟨fun e => h.safe (.inl e),?_⟩,p⟩
    intro y
    exact ⟨fun t => (h.mem y).mp (.inr t),fun u =>
      ((h.mem y).mpr u).resolve_left fun e => h.safe (.inl e)⟩
  · rintro ⟨r,h,p⟩
    exact ⟨r,⟨fun e => h.safe (e.elim id id),fun y =>
      ⟨fun t => (h.mem y).mp (t.resolve_left h.safe),fun u => .inr ((h.mem y).mpr u)⟩⟩,p⟩

theorem future_here (identity : K (CSL.ret id)) (X : Collect Loc) (P : Ctx Loc) :
    Sat (future K X ⟨_,identity⟩) P ↔ Sat (observe X) P := by
  have e : extend (CSL.ret id) X = X := by change (X >>= pure) = X; rw [bind_pure]
  unfold future
  rw [e,sat_normalize]

/-- Executing a command acts by prefixing it to each future test. -/
theorem future_step (closed : ∀ {f g}, K f → K g → K (f ;; g))
    {c} (t : K c) (X : Collect Loc) :
    future K (extend c X) = fun k => future K X ⟨c ;; k.val,closed t k.property⟩ := by
  funext k z
  unfold future
  simp only [extend_seq]

/-- A union of input families induces the pointwise union of profiles.
The empty family is included. -/
theorem future_union (K : Comp Loc → Prop) (X : I → Collect Loc) :
    future K (fun a z => ∃ i, X i a z) = fun k z => ∃ i, future K (X i) k z := by
  have union (c : Comp Loc) (z) :
      observe (extend c (fun a u => ∃ i, X i a u)) z ↔ ∃ i, observe (extend c (X i)) z := by
    have u := ((extend_iff _).mp ⟨c,rfl⟩).2.1 I X
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨i,m⟩ := (u a z).mp h
      exact ⟨i,a,m⟩
    · rintro ⟨i,a,m⟩
      exact ⟨a,(u a z).mpr ⟨i,m⟩⟩
  funext k z
  simp only [future,union,exists_or]

private theorem member_test (ok : ¬ m none) (y : Row Loc) :
    Sat m (Lower (AtRow y)) ↔ m (some y) := by
  constructor
  · rintro ⟨_,h,u⟩
    exact (h.mem y).mpr (lower_atRow.mp u)
  · intro e
    let r : Cap Loc := ⟨fun v => m (some v),y,e⟩
    exact ⟨r,⟨ok,fun _ => Iff.rfl⟩,lower_atRow.mpr e⟩

private theorem normalize_eq (safety : m none ↔ n none)
    (obs : ∀ P, Sat m P ↔ Sat n P) :
    (fun z => m none ∨ m z) = fun z => n none ∨ n z := by
  by_cases h : m none
  · simp [h,safety.mp h]
  have e : ¬ n none := mt safety.mpr h
  funext z
  apply propext
  cases z with
  | none => simp [e,h]
  | some y =>
    simp only [h,e,false_or]
    rw [← member_test h,← member_test e,obs]

/-- Adding a fixed successful alternative makes even complete silence
observable. This observation uses an ordinary assertion on the union. -/
private theorem safety_test (X : Collect Loc) (u : Row Loc) :
    Sat (observe (fun a z => X a z ∨ z = some u)) (fun _ => True) ↔ ¬ observe X none := by
  constructor
  · rintro ⟨_,h,_⟩ ⟨a,t⟩
    exact h.safe ⟨a,.inl t⟩
  · intro ok
    let r : Cap Loc := ⟨fun y => ∃ a, X a (some y) ∨ some y = some u,
      u,.allFree,.inr rfl⟩
    refine ⟨r,⟨?_,fun _ => Iff.rfl⟩,trivial⟩
    rintro ⟨a,t|t⟩
    · exact ok ⟨a,t⟩
    · cases t

/-- Any representation that supports ordinary observations, suffix
execution, and even one fixed successful alternative determines the
entire profile on its image. No assumptions about its other states. -/
theorem future_minimal {S : Type} (encode : Collect Loc → S)
    (read : ∀ {U V}, encode U = encode V → ∀ P, Sat (observe U) P ↔ Sat (observe V) P)
    (next : ∀ {U V}, encode U = encode V → ∀ k, K k →
      encode (extend k U) = encode (extend k V))
    (u : Row Loc) (join : ∀ {U V}, encode U = encode V →
      encode (fun a z => U a z ∨ z = some u) = encode (fun a z => V a z ∨ z = some u))
    (e : encode X = encode Y) : future K X = future K Y := by
  funext k
  have eq := next e _ k.property
  have h := read (join eq) (fun _ => True)
  rw [safety_test,safety_test] at h
  exact normalize_eq ⟨fun u => Classical.byContradiction fun b => h.mpr b u,
    fun u => Classical.byContradiction fun b => h.mp b u⟩ (read eq)

theorem future_observe (h : future K X = future K Y) {c} (d : K c) (P : Ctx Loc) :
    Sat (observe (extend c X)) P ↔ Sat (observe (extend c Y)) P := by
  have e := congrFun h ⟨c,d⟩
  unfold future at e
  rw [← sat_normalize (m := observe (extend c X)),e,sat_normalize]

private theorem safe_alternative {r : Cap Loc} (h : Sees X r) (k : Comp Loc) :
    Sat (observe (extend (either k (CSL.ret id)) X)) (fun _ => True) ↔
      ¬ observe (extend k X) none := by
  constructor
  · rintro ⟨_,u,_⟩ ⟨a,bad⟩
    apply u.safe
    refine ⟨a,(Outcome.fault _ (fun x => either k (CSL.ret id) x a)).mpr ?_⟩
    rcases (Outcome.fault _ (fun x => k x a)).mp bad with e|⟨x,m,f⟩
    · exact .inl e
    · exact .inr ⟨x,m,(either_eval ..).mpr (.inl f)⟩
  · intro safe
    obtain ⟨x,u⟩ := r.live
    obtain ⟨a,m⟩ := origin h u
    let c := either k (CSL.ret id)
    have live : observe (extend c X) (some x) :=
      ⟨a,step.mpr ⟨x,m,(either_eval ..).mpr (.inr rfl)⟩⟩
    refine ⟨⟨_,x,live⟩,⟨safe_extend h ?_,fun _ => Iff.rfl⟩,trivial⟩
    intro b y p e
    rcases (either_eval ..).mp e with f|f
    · exact safe ⟨b,(Outcome.fault _ (fun z => k z b)).mpr (.inr ⟨y,p,f⟩)⟩
    · cases f

/-- On legal intermediate states the ordinary theory of all suffixes
already recovers the profile if a continuation may offer the identity
as an alternative. No separate safety observation is then necessary. -/
theorem future_iff_live (alt : ∀ k, K k → K (either k (CSL.ret id)))
    {r s : Cap Loc} (hx : Sees X r) (hy : Sees Y s) :
    future K X = future K Y ↔ ∀ k, K k → ∀ P,
      Sat (observe (extend k X)) P ↔ Sat (observe (extend k Y)) P := by
  constructor
  · exact fun e _ u => future_observe e u
  · intro obs
    funext k
    have h := obs _ (alt _ k.property) (fun _ => True)
    rw [safe_alternative hx,safe_alternative hy] at h
    exact normalize_eq ⟨fun u => Classical.byContradiction fun b => h.mpr b u,
      fun u => Classical.byContradiction fun b => h.mp b u⟩ (obs _ k.property)

/-- Unrestricted semantic functions can probe any policy/row incidence.
Such probes are not assumed to be generated programs. -/
theorem future_all_iff :
    future (fun _ => True) X = future (fun _ => True) Y ↔
      X = Y ∨ (observe X none ∧ observe Y none) := by
  have absorb {U : Collect Loc} (h : observe U none) (k : Comp Loc) :
      observe (extend k U) none := by
    obtain ⟨a,m⟩ := h
    exact ⟨a,(Outcome.fault _ (fun x => k x a)).mpr (.inl m)⟩
  constructor
  · intro e
    have u := congrFun (congrFun e ⟨CSL.ret id,trivial⟩) none
    have idExt (U : Collect Loc) : extend (CSL.ret id) U = U := by
      change (U >>= pure) = _; rw [bind_pure]
    simp only [future,idExt,or_self] at u
    by_cases bad : observe X none
    · exact .inr ⟨bad,u ▸ bad⟩
    have ok : ¬ observe Y none := u ▸ bad
    left
    funext a z
    cases z with
    | none => exact propext (iff_of_false (fun m => bad ⟨a,m⟩) (fun m => ok ⟨a,m⟩))
    | some x =>
      let test : Comp Loc := fun y b v => y = x ∧ b = a ∧ v = some x
      have probe (U : Collect Loc) (h : ¬ observe U none) :
          future (fun _ => True) U ⟨test,trivial⟩ (some x) ↔ U a (some x) := by
        constructor
        · rintro (⟨b,m⟩|⟨b,m⟩)
          · rcases (Outcome.fault _ (fun y => test y b)).mp m with f|⟨_,_,_,_,f⟩
            · exact False.elim (h ⟨b,f⟩)
            · cases f
          · obtain ⟨_,t,rfl,rfl,_⟩ := step.mp m
            exact t
        · exact fun t => .inr ⟨a,step.mpr ⟨x,t,rfl,rfl,rfl⟩⟩
      exact propext (by rw [← probe X bad,← probe Y ok,e])
  · rintro (rfl|⟨h,k⟩)
    · rfl
    · funext c z
      exact propext (iff_of_true (.inl (absorb h c.val)) (.inl (absorb k c.val)))

/-- Choice of commands can also be performed on the representation.
Nonempty branches matter since the incoming fault must be propagated. -/
theorem future_choice [Nonempty I] (K : Comp Loc → Prop)
    (c : I → Comp Loc) (X : Collect Loc) :
    future K (extend (choice c) X) = fun k z => ∃ i, future K (extend (c i) X) k z := by
  have e : extend (choice c) X = (fun a z => ∃ i, extend (c i) X a z) := by
    funext a z
    apply propext
    simp only [extend_apply,Outcome.bind_mem,choice]
    constructor
    · rintro (v|⟨x,m,i,h⟩)
      · obtain ⟨i⟩ := ‹Nonempty I›
        exact ⟨i,.inl v⟩
      · exact ⟨i,.inr ⟨x,m,h⟩⟩
    · rintro ⟨i,v|⟨x,m,h⟩⟩
      · exact .inl v
      · exact .inr ⟨x,m,i,h⟩
  rw [e]
  exact future_union K (fun i => extend (c i) X)

/-- If the class of suffixes includes identity, the representation
always determines the public group on legal states. -/
theorem future_visible (identity : K (CSL.ret id)) {r s : Cap Loc}
    (hx : Sees X r) (hy : Sees Y s) (h : future K X = future K Y) : r = s := by
  let Q := Atom (Function.curry r.has)
  have same : Sat (observe X) Q ↔ Sat (observe Y) Q := by
    rw [← future_here identity X,← future_here identity Y,h]
  exact (atom_has.mp ((sat_iff hy Q).mp (same.mp ⟨r,hx,atom_has.mpr rfl⟩))).symm

end
end CSL
