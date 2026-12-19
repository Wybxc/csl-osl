import CSL.SafeDomain

/-! Which upper bounds survive forgetting the association between
allocator and reply? BoundedBy is already observable via ordinary
triples. It includes safety but permits a silent computation. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : Ctx Loc} {W : Value Loc → HProp Loc}
  {f g u v : Comp Loc} {x : Row Loc}

theorem bound_iff_safe_exits :
    BoundedBy P f W ↔ ∀ r, P r → ∀ x, r.has x → (∀ a, ¬ f x a none) ∧
      ∀ a y, f x a (some y) → row W y := by
  rw [boundedBy_rows]
  exact ⟨fun b r p _ m => bound_at_row.mp (upper_atom.mp (b p) m),
    fun h r p => upper_atom.mpr fun x m => bound_at_row.mpr (h r p x m)⟩

/-- All safety and upper tests detect exactly the safe domain and
the union of possible exits there. Unsafe rows do not constrain a
replacement. On safe rows a replacement may lose arbitrary exits. -/
theorem bound_transfer_iff :
    (∀ P W, BoundedBy P f W → BoundedBy P u W) ↔
    ∀ x, (∀ a, ¬ f x a none) → ∀ b z, u x b z → ∃ a, f x a z := by
  constructor
  · intro all x safe b z m
    let W := fun w h => ∃ a, f x a (some (w,h))
    have ref : BoundedBy (AtRow x) f W :=
      bound_at_row.mpr ⟨safe,fun a _ p => ⟨a,p⟩⟩
    obtain ⟨y,rfl,k⟩ := all _ _ ref (r := Group.one x) (fun _ => Iff.rfl) (x := x) rfl b z m
    exact k
  · intro sub P W h r p x m b z k
    obtain ⟨a,w⟩ := sub x (bound_iff_safe_exits.mp h r p x m).1 b z k
    exact h p m a z w

/-- The component contracts describe the largest class of semantic
replacements preserving their individual bounds. These contracts
guarantee the requested bound on all replacements exactly when the
ordinary nested bound holds. The converse uses just one completion of
the suffix, offering all its possible replies at every policy. -/
theorem guaranteed_bound_iff :
    (∀ u v, (∀ A B, BoundedBy A f B → BoundedBy A u B) →
      (∀ A B, BoundedBy A g B → BoundedBy A v B) → BoundedBy P (u ;; v) W) ↔
    BoundedBy P f (fun w h => BoundedBy (AtRow (w,h)) g W) := by
  constructor
  · intro all
    let k : Comp Loc := fun y _ z => ∃ b, g y b z
    have t := all f k (fun _ _ h => h) (bound_transfer_iff.mpr (fun _ _ _ _ h => h))
    apply bound_iff_safe_exits.mpr
    intro r p x m
    have ok := (bound_iff_safe_exits.mp t r p x m).1
    refine ⟨fun a h => ok a (seq_fault.mpr (.inl h)),?_⟩
    intro a y out
    apply bound_at_row.mpr
    constructor
    · intro b bad; exact ok a (seq_fault.mpr (.inr ⟨y,out,b,bad⟩))
    · intro b z l
      exact (bound_iff_safe_exits.mp t r p x m).2 a z (seq_normal.mpr ⟨y,out,b,l⟩)
  · intro h u v l k r p x m a z t
    have first := l _ _ h
    rcases (Outcome.bind_mem (u x a) (fun y => v y a) z).mp t with ⟨rfl,bad⟩|⟨y,o,w⟩
    · exact False.elim ((bound_iff_safe_exits.mp first r p x m).1 a bad)
    · have b : BoundedBy (AtRow y) g W := (bound_iff_safe_exits.mp first r p x m).2 a y o
      exact k _ _ b (r := Group.one y) (fun _ => Iff.rfl) (x := y) rfl a z w

theorem BoundedBy.bind (h : BoundedBy P f (fun w l => BoundedBy (AtRow (w,l)) g W)) :
    BoundedBy P (f ;; g) W :=
  guaranteed_bound_iff.mpr h _ _ (fun _ _ t => t) (fun _ _ t => t)

/-- Precisely when the bound calculation loses no information. Only
the final exit matters. It may have a different intermediate witness.
On rows where the original composite can fault, no bound is valid. -/
theorem bound_bind_iff :
    (∀ P W, BoundedBy P (f ;; g) W ↔ BoundedBy P f (fun w h => BoundedBy (AtRow (w,h)) g W)) ↔
    ∀ x, (∀ a, ¬ (f ;; g) x a none) → ∀ a y, f x a (some y) →
      ∀ b z, g y b z → ∃ d, (f ;; g) x d z := by
  constructor
  · intro rule x ok a y h b z u
    let W := fun w l => ∃ d, (f ;; g) x d (some (w,l))
    have t : BoundedBy (AtRow x) (f ;; g) W :=
      bound_at_row.mpr ⟨ok,fun d _ w => ⟨d,w⟩⟩
    have r : BoundedBy (AtRow y) g W := (bound_at_row.mp ((rule _ _).mp t)).2 a y h
    obtain ⟨w,rfl,m⟩ := r (r := Group.one y) (fun _ => Iff.rfl) (x := y) rfl b z u
    exact m
  · intro join P W
    refine ⟨?_,BoundedBy.bind⟩
    intro t
    apply bound_iff_safe_exits.mpr
    intro r p x m
    have safe := (bound_iff_safe_exits.mp t r p x m).1
    refine ⟨fun a h => safe a (seq_fault.mpr (.inl h)),?_⟩
    intro a y h s u w v b z e
    have eq : w = y := (u w).mp v
    subst w
    obtain ⟨d,k⟩ := join x safe a y h b z e
    exact t p m d z k

/-- Every generated program admits this simpler calculation. The same
allocator witnesses both steps, including a possible fault. -/
theorem Prog.bound_bind (p : Prog f) (q : Prog g) :
    BoundedBy P (f ;; g) W ↔ BoundedBy P f (fun w h => BoundedBy (AtRow (w,h)) g W) := by
  apply bound_bind_iff.mpr _ P W
  intro x _ a y h b z e
  exact ⟨.allFree,(Outcome.bind_mem ..).mpr (.inr ⟨y,p.allFree h,q.allFree e⟩)⟩


/-- For generated programs the complete comparison for this fragment
requires only the maximal policy. Each observation on the left is an
ordinary triple with a branch that witnesses progress independently. -/
theorem Prog.upper_transfer (p : Prog f) (q : Prog u) :
    (∀ (P : Ctx Loc) (B : Value Loc → HProp Loc),
      Triple P (Bind.withFallback f)
        (Upper (Atom fun z h => z = .unit ∨ ∃ w, z = .pair .unit w ∧ B w h)) →
      Triple P (Bind.withFallback u)
        (Upper (Atom fun z h => z = .unit ∨ ∃ w, z = .pair .unit w ∧ B w h))) ↔
    ∀ x, ¬ f x .allFree none → ∀ z, u x .allFree z → f x .allFree z := by
  simp only [← boundedBy_iff_fallback,bound_transfer_iff]
  constructor
  · intro h x ok z k
    obtain ⟨_,t⟩ := h x (fun _ w => ok (p.allFree w)) .allFree z k
    exact p.allFree t
  · intro h x ok _ z k
    exact ⟨.allFree,h x (ok _) z (q.allFree k)⟩

/-- Two distinct requirements make composition exact. First the
safe-domain test must be exact. Second, if a third call may use any
specified safety domain, the two ways of associating the domain
checks must agree. The third computation in this equivalence may be
any semantic arrow. In particular the test need not be generated. -/
theorem bound_laws :
    let safe := fun (k : Comp Loc) w h => ∀ a, ¬ k (w,h) a none
    (∀ P W, BoundedBy P (f ;; g) W ↔ BoundedBy P f (fun w h => BoundedBy (AtRow (w,h)) g W)) ↔
      (∀ u v, Refines u f → Refines v g → Refines (u ;; v) (f ;; g)) ∧
      ∀ (k : Comp Loc) x,
        (BoundedBy (AtRow x) f (safe g) ∧ BoundedBy (AtRow x) (f ;; g) (safe k)) ↔
        BoundedBy (AtRow x) f (fun w h => BoundedBy (AtRow (w,h)) g (safe k)) := by
  intro safe
  have forget (x W)
      (h : BoundedBy (AtRow x) f (fun w l => BoundedBy (AtRow (w,l)) g W)) :
      BoundedBy (AtRow x) f (safe g) := by
    obtain ⟨a,b⟩ := bound_at_row.mp h
    exact bound_at_row.mpr ⟨a,fun c y e => (bound_at_row.mp (b c y e)).1⟩
  constructor
  · intro rule
    constructor
    · apply refinement_bind_iff.mpr
      intro x ok
      exact forget x (fun _ _ => True) ((rule _ _).mp
        (bound_at_row.mpr ⟨ok,fun _ _ _ => trivial⟩))
    · exact fun k x => ⟨fun h => (rule _ _).mp h.2,fun h => ⟨forget _ _ h,h.bind⟩⟩
  · rintro ⟨replace,assoc⟩ P W
    refine ⟨?_,BoundedBy.bind⟩
    intro t
    let k : Comp Loc := fun y _ z => z = none ∧ ¬ row W y
    have test : safe k = W := by
      funext w h; apply propext
      exact ⟨fun p => Classical.byContradiction fun b => p .allFree ⟨rfl,b⟩,fun a _ b => b.2 a⟩
    apply boundedBy_rows.mpr
    intro r p; apply upper_atom.mpr
    intro y e
    have b : BoundedBy (AtRow y) (f ;; g) W := upper_atom.mp (boundedBy_rows.mp t p) e
    have check := assoc k y
    rw [test] at check
    exact check.mp ⟨refinement_bind_iff.mp replace _ (bound_at_row.mp b).1,b⟩

/-- The same proof of locality works on this fragment, including
a silent execution. There is no per-row productivity obligation. -/
theorem BoundedBy.frame (h : BoundedBy P f W) (p : Prog f) (F : HProp Loc) :
    BoundedBy (Resource F P) f (fun w => hsep (W w) F) := by
  rintro r ⟨s,Z,d,t⟩ w m a z u
  obtain ⟨x,l,k,rfl⟩ := (d.whole _).mp m
  obtain ⟨ok,normal⟩ := bound_iff_safe_exits.mp h s t x ((d.part _).mpr ⟨_,k⟩)
  have e := p.simulates a x l (d.legal k).1 (ok _)
  cases z with
  | none => exact False.elim (e.safe u)
  | some y =>
    obtain ⟨v,o,eq⟩ := e.2 u
    cases Option.some.inj eq
    exact ⟨_,rfl,v.2,l,(e.1 o).1,rfl,normal _ _ o,(d.legal k).2⟩

theorem bound_choice_iff {I : Type} [Nonempty I] (c : I → Comp Loc) :
    BoundedBy P (choice c) W ↔ ∀ i, BoundedBy P (c i) W := by
  refine ⟨fun h i _ p _ m a z e => h p m a z ⟨i,e⟩,?_⟩
  rintro h r p x m a z ⟨i,e⟩
  exact h i p m a z e

end
end CSL
