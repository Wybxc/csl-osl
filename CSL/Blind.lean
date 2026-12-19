import CSL.Cut
import CSL.Fiber
import CSL.Scratch

/-! A positive fragment for sequential replacement and full product framing.
Blindness is a theorem about an implementation, independent of program
generation and not needed for ordinary frame. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {I : Type} {c k g : Comp Loc} {P Q : Ctx Loc}

theorem Blind.bottom : Blind (Loc := Loc) CSL.bottom := fun _ _ _ => rfl
theorem Blind.ret (e : Value Loc → Value Loc) : Blind (CSL.ret e) := fun _ _ _ => rfl
theorem Blind.read (p : Value Loc) : Blind (CSL.read p) := fun _ _ _ => rfl
theorem Blind.write (p : Value Loc) (w : Value Loc) : Blind (CSL.write p w) := fun _ _ _ => rfl
theorem Blind.free (p : Value Loc) : Blind (CSL.free p) := fun _ _ _ => rfl

theorem Blind.seq (f : Blind c) (t : Blind k) : Blind (c ;; k) := by
  intro x a b
  change (c x a >>= fun y => k y a) = (c x b >>= fun y => k y b)
  rw [f x a b,show (fun y => k y a) = (fun y => k y b) from funext fun y => t y a b]

theorem Blind.input {f : Value Loc → Comp Loc} (u : ∀ v, Blind (f v)) : Blind (CSL.input f) :=
  fun x => u x.1 x

theorem Blind.choice {f : I → Comp Loc} (u : ∀ i, Blind (f i)) : Blind (CSL.choice f) := by
  intro x a b; funext z; apply propext
  exact exists_congr fun i => by rw [u i x a b]

theorem Blind.scratch (init w : Value Loc) (f : Value Loc → Value Loc) :
    Blind (Scratch.run init w (fun _ u => f u)) := by
  intro x a b; funext z; apply propext; rw [Scratch.hidden_eval,Scratch.hidden_eval]

/-- Single-call refinement suffices at the left of a policy-insensitive
continuation. This statement makes no claim about arbitrary prefixes. -/
theorem replace_before_blind (refineCall : ∀ M, Triple P c M → Triple P k M)
    (b : Blind g) (client : Triple P (c ;; g) Q) : Triple P (k ;; g) Q := by
  obtain ⟨M,u,v⟩ := client.cut_of_blind b
  exact (refineCall M u).bind v

/-- It suffices to compare policies on rows admitted by the local
precondition. The functional postcondition may be arbitrary. -/
theorem Triple.independent_on (t : Triple P c Q) (hc : Prog c)
    (b : ∀ ⦃s⦄, P s → ∀ ⦃x⦄, s.has x → ∀ a d, c x a = c x d)
    (R : HCtx Loc) : Triple (Sep P R) c (Sep Q R) := by
  rintro X ⟨r,h,s,T,d,e,p,g⟩
  subst r
  obtain ⟨u,hu,q⟩ := t.run (descend_sees h (tensor_splits d)) p
  obtain ⟨o,ho,m⟩ := frame_table hc h (tensor_splits d) hu
  have all (y f) (hy : u.has y) (hf : T.has f) :
      exits c X (fun x w => s.has x ∧ T.has w) y f := by
    obtain ⟨w,a,x,⟨hx,_⟩,_,v⟩ := (m.part y).mp hy
    obtain ⟨a',z⟩ := origin h (x := attach x f) ⟨x,f,hx,hf,rfl⟩
    exact ⟨a',x,⟨hx,hf⟩,z,by rw [b p hx (a'.down f) (a.down w)]; exact v⟩
  refine ⟨o,ho,u,T,fun y f hy hf => (m.legal (all y f hy hf)).1,?_,q,g⟩
  apply Group.ext; intro z; rw [m.whole]
  constructor
  · rintro ⟨y,f,r',rfl⟩
    exact ⟨y,f,(m.part _).mpr ⟨f,r'⟩,(m.legal r').2,rfl⟩
  · rintro ⟨y,f,hy,hf,rfl⟩
    exact ⟨y,f,all y f hy hf,rfl⟩

/-- Independent of the Tightness route. A policy-insensitive generated
program has the same complete local image in every background column. -/
theorem Triple.independent_of_blind (t : Triple P c Q) (hc : Prog c) (b : Blind c)
    (R : HCtx Loc) : Triple (Sep P R) c (Sep Q R) := by
  exact t.independent_on hc (fun _ _ x _ => b x) R

end
end CSL
