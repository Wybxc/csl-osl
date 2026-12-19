import CSL.CommandWorkspace
import CSL.CommandIndirect
import CSL.CommandLoops

/-! Redirect one formal port to a fresh cell. The original port holds
the descriptor throughout the call. Its value is reset at the end.
The transformation constructs a single source for all input heaps. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}
  {lib : (Fin n → Loc) → Cmd Loc} {u : Value Loc}

/-- The input value w is copied at run time and can contain pointers.
The reset value u is a fixed source literal. The same joint postcondition
works at every address. A callee that consumes the temporary cell
establishes a contract without that cell in Q. -/
theorem Source.temporary (src : Source lib) (i : Fin n) (reset : Literal u) :
    ∃ wrap, Source wrap ∧ ∀ (ι : Fin n → Loc) (w : Value Loc) (F : HProp Loc) (Q : HCtx Loc),
      (∀ b, Triple (Upper (Atom (hsep (pt (.loc b) w) F)))
        (lib (fun j => if j = i then b else ι j)) Q) →
      Triple (Upper (Atom (hsep (pt (.loc (ι i)) w) F))) (wrap ι)
        (Resource (pt (.loc (ι i)) u) (Fusion Q)) := by
  let args (j : Fin n) (ι : Fin n → Loc) :=
    if j = i then load (val (.loc (ι i))) else val (.loc (ι j))
  have arg (j) : Operand (args j) := by
    by_cases e : j = i
    · simp only [args,e,↓reduceIte]
      exact .load (.port i)
    · simp only [args,e,↓reduceIte]
      exact .port j
  obtain ⟨run,code,correct⟩ := src.indirect_frame arg
  let wrap := fun ι : Fin n → Loc =>
    let p := Value.loc (ι i)
    [cmd| *p := alloc(*p) ;; {run ι} ;; *p := u]
  have made : Source wrap :=
    .seq (.alloc (.port i) (.load (.port i))) (.seq code (.store (.port i) (.lit reset)))
  refine ⟨wrap,made,?_⟩
  intro ι w F Q localSpec
  let p := Value.loc (ι i)
  rw [resource_fusion]
  apply allocate_then _ _ _ _ (fun _ m => load_cell m)
  intro b
  let θ (j) := if j = i then b else ι j
  have reads (j f) (m : pt p (.loc b) f) : args j ι f = some (.loc (θ j)) := by
    by_cases e : j = i
    · simp only [args,θ,e,↓reduceIte]
      exact load_one m
    · simp only [args,θ,e,↓reduceIte,val]
  have call := (correct ι θ _ reads (localSpec b)).1
  rw [resource_upper_atom,hsep_comm _ (pt p _)] at call
  exact call.bind (reset_slot _ _ _ _)

end
end CSL.Cmd
