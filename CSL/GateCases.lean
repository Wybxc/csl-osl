import CSL.Gate
import CSL.Scratch

namespace CSL
noncomputable section
namespace Gate
open Receipt

/-- Both variants preserve exactly the whole enabled slice. One waits by
re-reading an unchanging cell, the other has an explicit divergent branch. -/
def spin (p : Addr) : Comp Word := input fun w =>
  read p.val ;; (loop waiting (read p.val) ;; constVal w)
def check (p : Addr) : Comp Word := input fun w =>
  read p.val ;; branch waiting bottom (constVal w)

theorem spin_closed (p : Addr) (h : Heap Word) (e : h.get p = some (bit false))
    (a : Allocator Word) (z) (n : Nat) :
    ¬ approx waiting (read p.val) n (bit false,h) a z := by
  induction n with
  | zero => exact fun v => v
  | succ n ih =>
    rw [approx_step (by rfl : waiting (bit false,h).1 = true)]
    rintro (⟨_,bad⟩|⟨y,m,u⟩)
    · cases (read_hit e _ a _).mp bad
    · have q := Option.some.inj ((read_hit e _ a _).mp m)
      subst y; exact ih u

theorem spin_eval (p : Addr) (x : Row Word) (h : installed p x.2) (a : Allocator Word) (z) :
    spin p x a z ↔ flagged p true x.2 ∧ z = some x := by
  obtain ⟨v,f⟩ := x
  obtain ⟨b,hb⟩ := h
  change f.get p = some (bit b) at hb
  change (read p.val ;; (loop waiting (read p.val) ;; constVal v)) (v,f) a z ↔ _
  rw [seq_single _ (read_hit hb _ a)]
  cases b with
  | true =>
    rw [seq_single _ (loop_done (b := waiting) (c := read p.val)
      (x := (bit true,f)) rfl a)]
    exact ⟨fun e => ⟨hb,e⟩,fun e => e.2⟩
  | false =>
    constructor
    · intro e
      rcases (Outcome.bind_mem (loop waiting (read p.val) (bit false,f) a)
        (fun y => constVal v y a) z).mp e with ⟨_,⟨n,bad⟩⟩|⟨_,⟨n,bad⟩,_⟩ <;>
          exact False.elim (spin_closed p f hb a _ n bad)
    · rintro ⟨b,_⟩
      change f.get p = some (bit true) at b
      simp [hb,bit,entry] at b

theorem check_eval (p : Addr) (x : Row Word) (h : installed p x.2) (a : Allocator Word) (z) :
    check p x a z ↔ flagged p true x.2 ∧ z = some x := by
  obtain ⟨v,f⟩ := x
  obtain ⟨b,hb⟩ := h
  change f.get p = some (bit b) at hb
  change (read p.val ;; branch waiting bottom (constVal v)) (v,f) a z ↔ _
  rw [seq_single _ (read_hit hb _ a)]
  cases b with
  | true => exact ⟨fun e => ⟨hb,e⟩,fun e => e.2⟩
  | false =>
    refine ⟨fun e => False.elim e,?_⟩
    rintro ⟨b,_⟩
    change f.get p = some (bit true) at b
    simp [hb,bit,entry] at b

theorem spin_ok (p : Addr) : Filter p (spin p) :=
  ⟨.input (fun _ => .seq (.read _) (.seq ((Prog.read p.val).loop waiting) (.constVal _))),
    fun P => Triple.selectRows P (spin_eval p)⟩
theorem check_ok (p : Addr) : Filter p (check p) :=
  ⟨.input (fun _ => .seq (.read _) (.branch _ .bottom (.constVal _))),
    fun P => Triple.selectRows P (check_eval p)⟩

end Gate
end
end CSL
