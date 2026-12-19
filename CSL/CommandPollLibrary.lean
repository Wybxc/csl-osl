import CSL.CommandUnframe
import CSL.CommandPollPayment

/-! A caller with two private invoice cells can now infer the
standalone requirement on the two-port polling library. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {lib : (Fin 2 → Loc) → Cmd Loc} {pay : Cmd Loc}

theorem record_within (q d : Loc) (i : Nat) {v : Value Loc} (lit : Literal v)
    {h : Heap Loc} (m : record (.loc q) (.loc d) i v h) : within [q,d] h := by
  obtain ⟨x,y,_,rfl,l,r⟩ := m
  exact within.join (within.cell (by simp) lit l) (within.cell (by simp) (.int _) r)

private theorem due_named (q d : Loc) (L : Nat) :
    Plus (Upper (Atom (due (.loc q) (.loc d) L true)))
        (Upper (Atom (due (.loc q) (.loc d) L false))) ⊢ᶜ
      Upper (Atom (within [q,d])) := by
  intro u m
  apply upper_atom.mpr
  intro h a
  rcases upper_atom.mp (plus_upper_iff.mp m).1 a with
    ⟨i,b,_,t⟩|⟨i,b,_,t⟩ <;> exact record_within q d i (.bool b) t

/-- The four-cell installation has a ledger and invoice outside both
library entries. Only the client supplies these two extra names. -/
theorem invoice_frame (ι : Fin 2 → Loc) (a r : Loc) (v k : Int)
    (distinct : [a,r,ι 0,ι 1].Nodup) :
    ∃ f, hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k)) f ∧
      (∀ p ∈ [ι 0,ι 1], f.get p = none) ∧ (∀ i, ι i ∈ [ι 0,ι 1]) ∧ a ≠ r := by
  let D := hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))
  let f := (Heap.cell r (.int k)).put a (some (.int v))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true] at distinct
  have model : D f := cell_intro (Heap.get_other _ _ distinct.1.1) (by simp)
  have clear : ∀ p ∈ [ι 0,ι 1], f.get p = none := by
    intro p t
    rcases List.mem_cons.mp t with rfl|t
    · simp [f,Heap.cell,Heap.put,Ne.symm distinct.1.2.1,Ne.symm distinct.2.1.1]
    · obtain rfl := List.mem_singleton.mp t
      simp [f,Heap.cell,Heap.put,Ne.symm distinct.1.2.2,Ne.symm distinct.2.1.2]
  have ports : ∀ i, ι i ∈ [ι 0,ι 1] := by
    intro i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> simp
  exact ⟨f,model,clear,ports,distinct.1.1⟩

/-- Nonzero matters for distinguishing the two final balances.
Distinct ports ensure a real initial heap. The implementation may use
arbitrary temporary cells so long as the reply format is guaranteed. -/
theorem library_iff (src : Source lib) (ι : Fin 2 → Loc) (a r : Loc)
    (distinct : [a,r,ι 0,ι 1].Nodup) (L : Nat) (v k : Int) (nz : v ≠ 0)
    (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))))) pay
      (Upper (Atom (pt (.loc r) (.int (k+v)))))) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    Triple (Upper (Atom (ready q d (.loc a) (.loc r) v k))) (lib ι)
      (Upper (Atom (hsep (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k)))
        (replies q d (fun _ _ => True))))) →
    (Triple (Upper (Atom (ready q d (.loc a) (.loc r) v k)))
      (collect q d (.loc a) L (lib ι) pay)
      (Plus (Atom (pt (.loc r) (.int (k+v)))) (Atom (pt (.loc r) (.int k)))) ↔
    Triple (Atom (record q d 0 .unit)) (lib ι)
      (Plus (Upper (Atom (due q d L true))) (Upper (Atom (due q d L false))))) := by
  intro q d shape
  refine ⟨fun paid => ?_,payment q d (.loc a) (.loc r) L v k prog spec (src.program ι)⟩
  have both := ((payment_iff q d (.loc a) (.loc r) L v k prog spec shape).mp paid).resolve_left nz
  obtain ⟨f,model,clear,ports,_⟩ := invoice_frame ι a r v k distinct
  have privateInput : Upper (Atom (record q d 0 .unit)) ⊢ᶜ Upper (Atom (within [ι 0,ι 1])) :=
    fun _ m => upper_atom.mpr (fun _ t => record_within _ _ 0 .unit (upper_atom.mp m t))
  have move := src.frame_iff ι _ ports f model
    (fun _ z _ => cell_unique _ _ (pt_unique _ _) z model) clear privateInput (due_named _ _ L)
  rw [resource_plus,resource_upper_atom,resource_upper_atom,resource_upper_atom,
    hsep_comm (record _ _ _ _),hsep_comm (due _ _ _ true),hsep_comm (due _ _ _ false)] at move
  exact (move.mp both).strengthen (fun s m => ⟨s,Group.incl_refl s,m⟩)

/-- Under the advertised marginal guarantees it suffices, and is
necessary, to demand one joint witness on the library's own cells. -/
theorem library_timely_iff (src : Source lib) (ι : Fin 2 → Loc) (a r : Loc)
    (distinct : [a,r,ι 0,ι 1].Nodup) (L : Nat) (v k : Int) (nz : v ≠ 0)
    (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))))) pay
      (Upper (Atom (pt (.loc r) (.int (k+v)))))) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    Triple (Atom (record q d 0 .unit)) (lib ι) (marginals q d) →
    (Triple (Upper (Atom (ready q d (.loc a) (.loc r) v k)))
      (collect q d (.loc a) L (lib ι) pay)
      (Plus (Atom (pt (.loc r) (.int (k+v)))) (Atom (pt (.loc r) (.int k)))) ↔
    Triple (Atom (record q d 0 .unit)) (lib ι) (Lower (Upper (Atom (due q d L true))))) := by
  intro q d shape
  have pre : Upper (Atom (record q d 0 .unit)) ⊢ᶜ Atom (record q d 0 .unit) :=
    upper_unique (cell_unique _ _ (pt_unique _ _))
  have whole := frame ((shape.strengthen pre).weaken (fun _ m => m.1)) (src.program ι)
    (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k)))
  rw [resource_upper_atom,resource_upper_atom,hsep_comm,hsep_comm (replies _ _ _)] at whole
  rw [library_iff src ι a r distinct L v k nz prog spec whole]
  exact ⟨fun t => t.weaken (fun _ u => (plus_upper_iff.mp u).2.1),
    fun t => (t.both shape).weaken (fun _ u => (joint_iff u.2).mpr u.1)⟩

end
end CSL.Cmd.Poll
