import CSL.QueueCases
import CSL.Requery

/-! Two polling libraries with identical public one-step contracts.
One can finish by reusing an offer in the second round. The product
of the two rounds retains the correlation that the one-step view loses. -/
namespace CSL
noncomputable section

theorem Replay.ret {V : Type} [Space V] {c k : Comp V} (f : Replay c k) (e : V → V) :
    Replay (c ;; CSL.ret e) (k ;; CSL.ret e) := by
  intro x a
  obtain ⟨s,⟨y,m⟩,u⟩ := f x a
  refine ⟨?_,⟨_,seq_normal.mpr ⟨y,m,rfl⟩⟩,?_⟩
  · intro bad
    rcases seq_fault.mp bad with h|⟨_,_,h⟩
    · exact s h
    · cases h
  · intro z hz
    obtain ⟨w,g,h⟩ := seq_normal.mp hz
    obtain ⟨b,t⟩ := u w g
    refine ⟨b,fun r => ?_⟩
    rw [seq_single _ t]
    cases Option.some.inj h
    rfl

namespace Queue
open Receipt Requery

/-- On the first poll, a positive reply finishes the request. A parked
request needs a negative reply. Only the latter call can flip the bit. -/
def retry (flip : Bool) : Comp Word :=
  input fun v =>
    query (if initial v then false else flip) ;;
    ret (fun w => if w.accepted = initial v then ready else parked)

theorem retry_prog (i : Bool) : Prog (retry i) :=
  .input fun _ => .seq (query_prog _) (.ret _)

theorem retry_replay (i j : Bool) : Replay (retry i) (retry j) := by
  intro x a
  exact ((query_replay (if initial x.1 then false else i)
    (if initial x.1 then false else j)).ret
      (fun w => if w.accepted = initial x.1 then ready else parked)) x a

theorem retry_same (P Q : Ctx Word) (i j : Bool) :
    Triple P (retry i) Q ↔ Triple P (retry j) Q :=
  ⟨fun t => t.replay (retry_replay j i),fun t => t.replay (retry_replay i j)⟩

theorem retry_eval (i : Bool) (x : Row Word) (a : Allocator Word) (z) :
    retry i x a z ↔ ∃ p, a.offers x.2 p ∧
      z = some ((if (answer (if initial x.1 then false else i) p).accepted = initial x.1
                 then ready else parked),x.2) := by
  simp only [retry,input,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨_,m⟩|⟨y,h,k⟩)
    · obtain ⟨_,_,e⟩ := (query_eval ..).mp m; contradiction
    · obtain ⟨p,hp,e⟩ := (query_eval ..).mp h
      cases Option.some.inj e
      exact ⟨p,hp,k⟩
  · rintro ⟨p,hp,rfl⟩
    exact .inr ⟨_,(query_eval ..).mpr ⟨p,hp,rfl⟩,rfl⟩

theorem retry_safe (i : Bool) : Preserves valid waiting (retry i) := by
  intro x m _ a z h
  obtain ⟨p,_,e⟩ := (retry_eval ..).mp h
  refine ⟨_,e,m.1,?_⟩
  generalize (answer (if initial x.1 then false else i) p).accepted = v
  split
  · exact fun _ => rfl
  · intro bad; contradiction

/-- When the first reply is negative, the very same address is still an
available witness. We never require the next allocation to be deterministic. -/
theorem retry_pair_ready (a : Allocator Word) :
    (retry false ;; branch waiting (retry false) (ret id)) (state start) a
      (some (state ready)) := by
  obtain ⟨p,hp⟩ := a.ready Heap.emp
  apply seq_normal.mpr
  cases e : color p
  · refine ⟨state parked,(retry_eval ..).mpr ⟨p,hp,?_⟩,?_⟩
    · simp [state,initial,start,answer,bit,entry,e]
    · rw [branch_true (by rfl : waiting (state parked).1 = true)]
      exact (retry_eval ..).mpr ⟨p,hp,by simp [state,initial,parked,answer,bit,entry,e]⟩
  · refine ⟨state ready,(retry_eval ..).mpr ⟨p,hp,?_⟩,?_⟩
    · simp [state,initial,start,answer,bit,entry,e]
    · rw [branch_false (by rfl : waiting (state ready).1 = false)]; rfl

end Queue
end
end CSL
