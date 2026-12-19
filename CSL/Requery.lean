import CSL.Cut
import CSL.Receipt
import CSL.Scratch
import CSL.Witness

/-! Single-call contracts do not in general characterize replacement in
a sequential context. Two total implementations have exactly the same theory
of public Triples, but one and the same client distinguishes them. -/
namespace CSL.Requery
noncomputable section
open Receipt

def color (p : Word) : Bool := decide (p.number % 2 = 1)
def answer (invert : Bool) (p : Word) : Word :=
  bit (if invert then !color p else color p)
def query (invert : Bool) : Comp Word :=
  Scratch.run Space.unit Space.unit (fun p _ => answer invert p)

theorem query_prog (i : Bool) : Prog (query i) := Scratch.program ..

theorem query_eval (i : Bool) (x : Row Word) (a : Allocator Word) (z) :
    query i x a z ↔ ∃ p, a.offers x.2 p ∧ z = some (answer i p,x.2) :=
  Scratch.eval ..

private theorem loc_val (p : Addr) : loc p.val.number = p := by
  rcases p with ⟨⟨b,n⟩,e⟩
  change b = false at e
  subst b; rfl

/-- Every finite heap leaves room for a fresh address of either color.
No probabilistic or fairness assumption. -/
theorem choose_color (h : Heap Word) (b : Bool) : ∃ p, h.get p = none ∧ color p = b := by
  obtain ⟨xs,fin⟩ := h.finite
  obtain ⟨p,hp⟩ := Space.fresh (xs.map (fun q => loc (q.val.number / 2)))
  let n := p.val.number
  let q := loc (2*n + if b then 1 else 0)
  have e : loc (q.val.number / 2) = p := by
    have k : q.val.number / 2 = p.val.number := by
      change (2*p.val.number + (if b then 1 else 0)) / 2 = p.val.number
      cases b <;> simp <;> omega
    rw [k,loc_val]
  refine ⟨q,fin q (fun m => hp (List.mem_map.mpr ⟨q,m,e⟩)),?_⟩
  change decide ((2*n + (if b then 1 else 0)) % 2 = 1) = b
  cases b <;> simp <;> omega

theorem realize (h : Heap Word) (i b : Bool) :
    ∃ p : Addr, h.get p = none ∧ answer i p = bit b := by
  obtain ⟨p,hp,c⟩ := choose_color h (if i then !b else b)
  exact ⟨p,hp,by cases i <;> simp [answer,c]⟩

theorem query_replay (i j : Bool) : Replay (query i) (query j) := by
  intro x a
  obtain ⟨p,hp⟩ := a.ready x.2
  refine ⟨?_,⟨_,(query_eval ..).mpr ⟨p,hp,rfl⟩⟩,?_⟩
  · intro e; obtain ⟨_,_,k⟩ := (query_eval ..).mp e; contradiction
  · intro y hy
    obtain ⟨q,_,k⟩ := (query_eval ..).mp hy
    cases Option.some.inj k
    obtain ⟨s,hs,e⟩ := realize x.2 j (if i then !color q else color q)
    refine ⟨prefer (fun _ => s),fun z => ?_⟩
    rw [query_eval]
    have v : answer j s = answer i q := e
    simp [prefer_free (pick := fun _ => s) hs,v]

/-- All public preconditions, all public postconditions, arbitrary heaps.
This includes all joint assertions, not only singleton/pointwise tests. -/
theorem same_theory (P Q : Ctx Word) (i j : Bool) :
    Triple P (query i) Q ↔ Triple P (query j) Q :=
  ⟨fun t => t.replay (query_replay j i),fun t => t.replay (query_replay i j)⟩

def compareAgain : Comp Word := input fun v =>
  query false ;; ret (fun w => bit (w.accepted == v.accepted))

theorem compare_prog : Prog compareAgain :=
  .input fun _ => .seq (query_prog false) (.ret _)

theorem compare_eval (x : Row Word) (a : Allocator Word) (z) :
    compareAgain x a z ↔ ∃ q, a.offers x.2 q ∧
      z = some (bit (color q == x.1.accepted),x.2) := by
  change (query false x a >>= fun y =>
    (ret fun w => bit (w.accepted == x.1.accepted)) y a) z ↔ _
  rw [Outcome.bind_mem]
  constructor
  · rintro (⟨_,k⟩|⟨y,m,h⟩)
    · obtain ⟨_,_,e⟩ := (query_eval ..).mp k; contradiction
    · obtain ⟨p,hp,e⟩ := (query_eval ..).mp m
      cases Option.some.inj e
      exact ⟨p,hp,h⟩
  · rintro ⟨q,hq,rfl⟩
    exact .inr ⟨_,(query_eval ..).mpr ⟨q,hq,rfl⟩,rfl⟩

def same (i : Bool) (p q : Addr) := color q == (answer i p).accepted

theorem twice (i : Bool) (x : Row Word) (a : Allocator Word) (z) :
    (query i ;; compareAgain) x a z ↔
      ∃ p q, a.offers x.2 p ∧ a.offers x.2 q ∧ z = some (bit (same i p q),x.2) := by
  change (query i x a >>= fun y => compareAgain y a) z ↔ _
  rw [Outcome.bind_mem]
  constructor
  · rintro (⟨_,k⟩|⟨y,m,h⟩)
    · obtain ⟨_,_,e⟩ := (query_eval ..).mp k; contradiction
    · obtain ⟨p,hp,e⟩ := (query_eval ..).mp m
      cases Option.some.inj e
      obtain ⟨q,hq,g⟩ := (compare_eval ..).mp h
      exact ⟨p,q,hp,hq,g⟩
  · rintro ⟨p,q,hp,hq,rfl⟩
    exact .inr ⟨_,(query_eval ..).mpr ⟨p,hp,rfl⟩,(compare_eval ..).mpr ⟨q,hq,rfl⟩⟩

theorem same_plain (p : Addr) : same false p p = true := by
  simp [same,answer,bit,entry]
theorem different_inverted (p : Addr) : same true p p = false := by
  unfold same answer bit entry
  cases color p <;> rfl

/-- The counterexample does not use a dead branch or a fault. -/
theorem total_both (i : Bool) (x : Row Word) (a : Allocator Word) :
    (¬ (query i ;; compareAgain) x a none) ∧
    ∃ y, (query i ;; compareAgain) x a (some y) := by
  obtain ⟨p,hp⟩ := a.ready x.2
  refine ⟨?_,⟨_,(twice ..).mpr ⟨p,p,hp,hp,rfl⟩⟩⟩
  intro b; obtain ⟨_,_,_,_,eq⟩ := (twice ..).mp b; contradiction

def agrees (h : Heap Word) : Ctx Word :=
  Both (Upper (Atom (fun v f => ∃ b, (v,f) = (bit b,h)))) (Lower (AtRow (bit true,h)))

theorem client (x : Row Word) :
    Triple (AtRow x) (query false ;; compareAgain) (agrees x.2) := by
  have bound : Triple (AtRow x) (query false ;; compareAgain)
      (Upper (Atom (fun v f => ∃ b, (v,f) = (bit b,x.2)))) := by
    refine (Triple.each (p := fun v f => (v,f) = x) ?_).strengthen
      (fun r m => ⟨r,Group.incl_refl r,m⟩)
    intro y u a
    change y = x at u; subst y
    refine ⟨(total_both ..).1,(total_both ..).2,?_⟩
    intro y hy
    obtain ⟨p,q,_,_,e⟩ := (twice ..).mp hy
    exact ⟨_,Option.some.inj e⟩
  rintro X ⟨r,h,m⟩
  obtain ⟨s,l,u⟩ := bound.run h m
  obtain ⟨a,ha⟩ := origin h ((m x).mpr rfl)
  obtain ⟨p,hp⟩ := a.ready x.2
  refine ⟨s,l,u,lower_atRow.mpr ((exit_iff l _).mpr ⟨a,x,ha,?_⟩)⟩
  exact (twice ..).mpr ⟨p,p,hp,hp,by rw [same_plain]⟩

theorem switched_fails (x : Row Word) :
    ¬ Triple (AtRow x) (query true ;; compareAgain) (agrees x.2) := by
  intro t
  obtain ⟨p,hp⟩ := x.2.fresh
  let a := prefer (fun _ : Heap Word => p)
  obtain ⟨s,h,_,w⟩ := t.test a x (fun _ => Iff.rfl)
  have hy := lower_atRow.mp w
  obtain ⟨q,r,hq,hr,e⟩ := (twice ..).mp ((h.mem _).mpr hy)
  have e1 := (prefer_free (pick := fun _ => p) hp q).mp hq
  have e2 := (prefer_free (pick := fun _ => p) hp r).mp hr
  subst q; subst r
  rw [different_inverted] at e
  simp [bit,entry] at e

/-- Bind is sound. Its converse fails even with *arbitrary* public M. -/
theorem no_public_cut (x : Row Word) :
    ¬ HasCut (AtRow x) (query false) compareAgain (agrees x.2) := by
  rintro ⟨M,t,u⟩
  exact switched_fails x (((same_theory _ _ false true).mp t).bind u)

theorem not_stable (x : Row Word) :
    ¬ StableCut (AtRow x) (query false) compareAgain (agrees x.2) :=
  fun h => no_public_cut x (cut_iff.mpr ⟨client x,h⟩)

/-- Nor does reusing a policy force all its choices to be identical. -/
theorem can_mismatch (x : Row Word) :
    (query false ;; compareAgain) x Allocator.allFree (some (bit false,x.2)) := by
  obtain ⟨p,hp,fp⟩ := choose_color x.2 false
  obtain ⟨q,hq,fq⟩ := choose_color x.2 true
  exact (twice ..).mpr ⟨p,q,hp,hq,by simp [same,answer,bit,entry,fp,fq]⟩

end
end CSL.Requery
