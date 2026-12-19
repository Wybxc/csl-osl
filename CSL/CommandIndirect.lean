import CSL.CommandSource
import CSL.CommandFrame

/-! Supply library ports by re-reading expressions on a disjoint caller
heap. The result is an ordinary source command. There is no saved copy
of a port table in the runtime state. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n m : Nat}
  {args : Fin n → (Fin m → Loc) → Expr Loc}
  {e : (Fin n → Loc) → Expr Loc} {lib : (Fin n → Loc) → Cmd Loc}

/-- Substitute source operands for the declared ports. At any heap
where the operands give the intended addresses, the two expressions
have exactly the same value, including undefinedness. -/
theorem Operand.indirect (expr : Operand e) (given : ∀ i, Operand (args i)) :
    ∃ t, Operand t ∧ ∀ (κ : Fin m → Loc) (ι : Fin n → Loc) g,
      (∀ i, args i κ g = some (.loc (ι i))) → t κ g = e ι g := by
  induction expr with
  | lit l => exact ⟨_,.lit l,by intros; rfl⟩
  | port i => exact ⟨_,given i,fun _ _ _ u => u i⟩
  | load _ ih =>
    obtain ⟨_,d,left⟩ := ih
    exact ⟨_,.load d,fun κ ι g h => by simp only [Cmd.load,left κ ι g h]⟩
  | equal _ _ ih ij =>
    obtain ⟨_,d,left⟩ := ih
    obtain ⟨_,v,right⟩ := ij
    exact ⟨_,.equal d v,fun κ ι g h => by simp only [Cmd.equal,left κ ι g h,right κ ι g h]⟩
  | arith op _ _ ih ij =>
    obtain ⟨_,d,left⟩ := ih
    obtain ⟨_,v,right⟩ := ij
    exact ⟨_,.arith op d v,fun κ ι g h => by
      simp only [Cmd.arith,left κ ι g h,right κ ι g h]⟩
  | less _ _ ih ij =>
    obtain ⟨_,d,left⟩ := ih
    obtain ⟨_,v,right⟩ := ij
    exact ⟨_,.less d v,fun κ ι g h => by simp only [Cmd.less,left κ ι g h,right κ ι g h]⟩
  | select _ _ _ ig ih ij =>
    obtain ⟨_,t,test⟩ := ig
    obtain ⟨_,d,left⟩ := ih
    obtain ⟨_,v,right⟩ := ij
    exact ⟨_,.select t d v,fun κ ι g h => by
      simp only [Cmd.select,test κ ι g h,left κ ι g h,right κ ι g h]⟩

/-- Agreement of the original and an expanded implementation on a stable
caller frame. Used to check hand-written code as well as source existence. -/
def agrees (f : Heap Loc) (c d : Cmd Loc) : Prop :=
  ∀ h a, h.disj f → ¬ c h (a.down f) none → d (h.join f) a = c (h.join f) a

variable {c d k l : Cmd Loc} {f : Heap Loc}

/-- The prefix cannot change the caller's descriptor on any path on
which the second command is entered. No prefix progress is required. -/
theorem agrees_seq (pc : Program c) (left : agrees f c d) (right : agrees f k l) :
    agrees f (c ;; k) (d ;; l) := by
  intro h a sep ok
  have safe : ¬ c h (a.down f) none := fun bad => ok (.inl ⟨rfl,bad⟩)
  have sim := pc.simulates a h f sep safe
  have next (g) (m : c (h.join f) a (some g)) : l g a = k g a := by
    obtain ⟨x,u,eq⟩ := (sim.2 _).mp m
    cases Option.some.inj eq
    exact right x a (sim.1 u) (fun bad => ok (.inr ⟨x,u,bad⟩))
  funext z
  apply propext
  simp only [seq,extend_apply,Outcome.bind_mem,left h a sep safe]
  apply or_congr Iff.rfl
  apply exists_congr
  intro g
  exact and_congr_right fun m => by rw [next g m]

theorem agrees_branch {p q : Expr Loc} (test : ∀ h : Heap Loc, h.disj f → q (h.join f) = p (h.join f))
    (read : ReadOnly p) (yes : agrees f c d) (no : agrees f k l) :
    agrees f (branch p c k) (branch q d l) := by
  intro h a sep ok
  rw [branch,branch,test h sep]
  cases tr : p h with
  | none => exact (ok (by simp [branch,tr])).elim
  | some v =>
    rw [read.frame sep tr]
    cases v with
    | bool b =>
      cases b
      · exact no h a sep (by simpa only [branch,tr] using ok)
      · exact yes h a sep (by simpa only [branch,tr] using ok)
    | _ => exact (ok (by simp [branch,tr])).elim

theorem agrees_choice {J : Type} {cs ds : J → Cmd Loc}
    (all : ∀ j, agrees f (cs j) (ds j)) : agrees f (choice cs) (choice ds) := by
  intro h a sep ok
  funext z
  exact propext (exists_congr fun j => by rw [all j h a sep (fun b => ok ⟨j,b⟩)])

theorem agrees_loop {p q : Expr Loc}
    (test : ∀ h : Heap Loc, h.disj f → q (h.join f) = p (h.join f))
    (read : ReadOnly p) (made : Program c) (body : agrees f c d) :
    agrees f (loop p c) (loop q d) := by
  apply agrees_choice (cs := approx p c) (ds := approx q d)
  intro j
  induction j with
  | zero => exact fun _ _ _ _ => rfl
  | succ j next => exact agrees_branch test read (agrees_seq made body next) (fun _ _ _ _ => rfl)

/-- One ordinary command is constructed *before* the caller supplies
any addresses. Each initial heap can contain different pointers. -/
theorem Source.indirect (src : Source lib) (given : ∀ i, Operand (args i)) :
    ∃ run, Source run ∧ ∀ (κ : Fin m → Loc) (ι : Fin n → Loc) (f : Heap Loc),
      (∀ i, args i κ f = some (.loc (ι i))) →
      ∀ (h : Heap Loc) (a : Allocator Loc), h.disj f → ¬ lib ι h (a.down f) none →
        run κ (h.join f) a = lib ι (h.join f) a := by
  have reads {κ : Fin m → Loc} {ι : Fin n → Loc} {f h : Heap Loc}
      (pin : ∀ i, args i κ f = some (.loc (ι i))) (sep : h.disj f) :
      ∀ i, args i κ (h.join f) = some (.loc (ι i)) := by
    rw [Heap.join_comm sep]
    exact fun i => ((given i).readOnly κ).frame sep.symm (pin i)
  induction src with
  | «skip» => exact ⟨_,.skip,by intros; rfl⟩
  | diverge => exact ⟨_,.diverge,by intros; rfl⟩
  | store p v =>
    obtain ⟨_,d,dest⟩ := p.indirect given
    obtain ⟨_,e,rhs⟩ := v.indirect given
    refine ⟨_,.store d e,?_⟩
    intro κ ι f pin h a sep _
    funext z
    simp only [Cmd.store,slot,dest κ ι _ (reads pin sep),rhs κ ι _ (reads pin sep)]
  | alloc p v =>
    obtain ⟨_,d,dest⟩ := p.indirect given
    obtain ⟨_,e,rhs⟩ := v.indirect given
    refine ⟨_,.alloc d e,?_⟩
    intro κ ι f pin h a sep _
    funext z
    simp only [Cmd.alloc,slot,dest κ ι _ (reads pin sep),rhs κ ι _ (reads pin sep)]
  | free p =>
    obtain ⟨_,d,dest⟩ := p.indirect given
    refine ⟨_,.free d,?_⟩
    intro κ ι f pin h a sep _
    funext z
    simp only [Cmd.free,slot,dest κ ι _ (reads pin sep)]
  | seq pc _ ih ik =>
    obtain ⟨_,l,left⟩ := ih
    obtain ⟨_,r,right⟩ := ik
    exact ⟨_,.seq l r,fun κ ι f p =>
      agrees_seq (pc.program ι) (left κ ι f p) (right κ ι f p)⟩
  | @choice J inst cs _ ih =>
    obtain ⟨ds,t⟩ := Classical.axiomOfChoice ih
    refine ⟨_,.choice (cs := ds) (fun j => (t j).1),?_⟩
    intro κ ι f p
    exact agrees_choice (cs := fun j => cs j ι) (ds := fun j => ds j κ)
      (fun j => (t j).2 κ ι f p)
  | branch test _ _ ih ik =>
    obtain ⟨_,u,r⟩ := test.indirect given
    obtain ⟨_,l,left⟩ := ih
    obtain ⟨_,g,right⟩ := ik
    exact ⟨_,.branch u l g,fun κ ι f p => agrees_branch
      (fun _ sep => r κ ι _ (reads p sep)) (test.readOnly ι)
      (left κ ι f p) (right κ ι f p)⟩
  | @loop t body test pb ih =>
    obtain ⟨q,u,r⟩ := test.indirect given
    obtain ⟨run,v,step⟩ := ih
    refine ⟨_,.loop u v,?_⟩
    intro κ ι f p
    exact agrees_loop (fun _ sep => r κ ι _ (reads p sep)) (test.readOnly ι)
      (pb.program ι) (step κ ι f p)

theorem frame_rewrite {F : HProp Loc} {P Q : HCtx Loc}
    (pc : Program c) (t : Triple P c Q) (sameOn : ∀ f, F f → agrees f c d) :
    Triple (Resource F P) d (Resource F Q) ∧
    ∀ ⦃r⦄, Resource F P r → ∀ ⦃g⦄, r.has g → d g = c g := by
  have same : ∀ ⦃r⦄, Resource F P r → ∀ ⦃g⦄, r.has g → d g = c g := by
    rintro _ ⟨s,p,split,_⟩ g m
    obtain ⟨h,f,d,rfl,u,w⟩ := split g m
    obtain ⟨_,out,_⟩ := t.run (spread_sees s) p
    funext a
    exact sameOn f w h a d
      (step_safe out (a := a.down f) ⟨h,u,rfl⟩)
  exact ⟨(frame t pc F).congr (fun _ p _ j => (same p j).symm),same⟩

/-- A descriptor readable from the frame can be used in a shared
suffix even if the original proof has no public cut before that suffix.
The replacement must agree at every possible disjoint extension. -/
theorem frame_suffix {F : HProp Loc} {P Q : HCtx Loc}
    (pc : Program c) (pk : Program k) (t : Triple P (c ;; k) Q)
    (same : ∀ h f : Heap Loc, h.disj f → F f → l (h.join f) = k (h.join f)) :
    Triple (Resource F P) (c ;; l) (Resource F Q) := by
  apply (frame_rewrite (d := c ;; l) (F := F) (pc.seq pk) t ?_).1
  intro f own
  exact agrees_seq pc (fun _ _ _ _ => rfl)
    (fun h a sep _ => congrFun (same h f sep own) a)

/-- The dynamic arguments must all be readable on the caller's side.
The *same* run works for every wiring and contract. The equality also
licenses substitution before any suffix on that domain. -/
theorem Source.indirect_frame (src : Source lib) (given : ∀ i, Operand (args i)) :
    ∃ run, Source run ∧ ∀ (κ : Fin m → Loc) (ι : Fin n → Loc)
      (F : HProp Loc) {P Q : HCtx Loc},
      (∀ i f, F f → args i κ f = some (.loc (ι i))) →
      Triple P (lib ι) Q →
      Triple (Resource F P) (run κ) (Resource F Q) ∧
      ∀ ⦃r⦄, Resource F P r → ∀ ⦃g⦄, r.has g → run κ g = lib ι g := by
  obtain ⟨run,proof,correct⟩ := src.indirect given
  refine ⟨run,proof,?_⟩
  intro κ ι F P Q pin t
  exact frame_rewrite (src.program ι) t (fun f w => correct κ ι f (fun i => pin i f w))

end
end CSL.Cmd
