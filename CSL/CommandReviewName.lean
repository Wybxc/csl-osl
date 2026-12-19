import CSL.CommandReviewProducts

/-! What changes if the caller declares its status address to a
library? A temporary allocation can distinguish a reserved cell even
when the library never reads or writes through the extra entry. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {v : Bool}
  {h : Heap Loc} {c d : Cmd Loc} {w : Value Loc}

/-- Save a decision, compare the scratch address to a declared name,
then restore the decision and release the scratch cell on either path. -/
def onMatch (x p : Value Loc) (same other : Cmd Loc) : Cmd Loc :=
  [cmd| *x := alloc(*x) ;;
    if: *x == p then ({copyFlag x} ;; {same}) else ({copyFlag x} ;; {other})]

theorem onMatch_source {n : Nat} {left right : (Fin n → Loc) → Cmd Loc}
    (i j : Fin n) (l : Source left) (r : Source right) :
    Source (fun ι => onMatch (.loc (ι i)) (.loc (ι j)) (left ι) (right ι)) := by
  have back := (copyFlag_source (Loc := Loc)).reindex (fun _ => i)
  exact .seq (.alloc (.port i) (.load (.port i)))
    (.branch (.equal (.load (.port i)) (.port j)) (.seq back l) (.seq back r))

theorem onMatch_eval (bit : h.get q = some (.bool v)) (c d : Cmd Loc)
    (t : Loc) (a : Allocator Loc) (z) :
    onMatch (.loc q) (.loc t) c d h a z ↔
      ∃ b, a.offers h b ∧ (if b = t then c else d) h a z := by
  let x := Value.loc q
  let p := Value.loc t
  let next := [cmd| if: *x == p then ({copyFlag x} ;; {c}) else ({copyFlag x} ;; {d})]
  have go b (o : a.offers h b) :
      next ((h.put b (some (.bool v))).put q (some (.loc b))) a z ↔
        (if b = t then c else d) h a z := by
    have ne : b ≠ q := by rintro rfl; simpa [bit] using a.clear o
    have back := copyFlag_eval ne (a.clear o) bit a
    rw [bit] at back
    let g := (h.put b (some (.bool v))).put q (some (.loc b))
    have check : [operand| *x == p] g = some (.bool (decide (b = t))) := by
      simp [equal,load,val,g,x,p]
    change next g a z ↔ _
    rw [show next = branch [operand| *x == p] (copyFlag x ;; c) (copyFlag x ;; d) from rfl,
      branch,check]
    by_cases eq : b = t
    · rw [ite_eq_left eq,decide_eq_true eq]; exact seq_single _ back z
    · rw [ite_eq_right eq,decide_eq_false eq]; exact seq_single _ back z
  have read : load (val (.loc q)) h = some (.bool v) := bit
  change (alloc (val (.loc q)) (load (val (.loc q))) ;; next) h a z ↔ _
  rw [seq,extend_apply,Outcome.bind_mem]
  simp only [alloc,read,slot_val q bit]
  constructor
  · rintro (⟨_,_,_,bad⟩|⟨_,⟨b,o,e⟩,run⟩)
    · contradiction
    · cases Option.some.inj e; exact ⟨b,o,(go b o).mp run⟩
  · rintro ⟨b,o,u⟩
    exact .inr ⟨_,⟨b,o,rfl⟩,(go b o).mpr u⟩

theorem onMatch_live (bit : h.get q = some (.bool v)) (live : h.get t = some w)
    (c d : Cmd Loc) (a : Allocator Loc) :
    onMatch (.loc q) (.loc t) c d h a = d h a := by
  funext z
  apply propext
  rw [onMatch_eval bit]
  have other b (o : a.offers h b) : b ≠ t := by rintro rfl; simpa [live] using a.clear o
  constructor
  · rintro ⟨b,o,u⟩
    rwa [ite_eq_right (other b o)] at u
  · intro u
    obtain ⟨b,o⟩ := a.ready h
    exact ⟨b,o,by rwa [ite_eq_right (other b o)]⟩

theorem onMatch_vacant (bit : h.get q = some (.bool v)) (empty : h.get t = none)
    (c d : Cmd Loc) :
    onMatch (.loc q) (.loc t) c d h (prefer (fun _ => t)) = c h (prefer (fun _ => t)) := by
  funext z
  apply propext
  rw [onMatch_eval bit]
  simp only [prefer_free (pick := fun _ => t) empty,exists_eq_left,ite_true]

end
end CSL.Cmd.Settlement
