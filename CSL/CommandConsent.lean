import CSL.CommandAuditOpening
import CSL.CommandReplacement

/-! An authorization bit is an input to the review, not a persistent
logical variable. A wrong implementation flips the bit after the
caller has opened its workspace. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {P R : HCtx Loc}

def consent (x y : Value Loc) (b : Bool) : HProp Loc :=
  hsep (pt y (.bool b)) (pt x y)

def authorize (x y : Value Loc) : Cmd Loc :=
  [cmd| if: *y then *x := #true else (free(y) ;; *x := #false)]

def flipBit (y : Value Loc) : Cmd Loc := [cmd| *y := (*y == #false)]

theorem authorize_source :
    Source (fun ι : Fin 2 → Loc => authorize (.loc (ι 0)) (.loc (ι 1))) := by
  unfold authorize
  cmd_source

theorem flipBit_source : Source (fun ι : Fin 1 → Loc => flipBit (.loc (ι 0))) := by
  unfold flipBit
  cmd_source

theorem contrary_source :
    Source (fun ι : Fin 2 → Loc =>
      flipBit (.loc (ι 1)) ;; authorize (.loc (ι 0)) (.loc (ι 1))) :=
  .seq (flipBit_source.reindex (fun _ => 1)) authorize_source

theorem flip_bit (y : Value Loc) (b : Bool) (F : HProp Loc) :
    Triple (Atom (hsep (pt y (.bool b)) F)) (flipBit y)
      (Atom (hsep (pt y (.bool (!b))) F)) := by
  apply assign
  intro h m
  have read := load_cell m
  cases b <;> simp [equal,read,val]

/-- The two exact contributions are exchanged, with no weakening of
the whole premise. -/
theorem flip_pair (x y : Value Loc) :
    let P := Plus (Atom (consent x y true)) (Atom (consent x y false))
    Triple P (flipBit y) P := by
  intro P
  apply ((flip_bit y true (pt x y)).plus (flip_bit y false (pt x y))).weaken
  intro s m
  obtain ⟨u,v,rfl,no,yes⟩ := plus_iff.mp m
  exact plus_iff.mpr ⟨v,u,Group.ext (fun _ => or_comm),yes,no⟩

/-- An involution on the two input classes preserves the theory
of every suffix, even with a varying correlated workspace. The
inverse is proved by two ordinary one-cell contracts. -/
theorem flip_before (x y : Value Loc) (W : HProp Loc) (k : Cmd Loc) :
    let P := Resource W (Plus (Atom (consent x y true)) (Atom (consent x y false)))
    Triple P (flipBit y ;; k) R ↔ Triple P k R := by
  intro P
  have made : Program (flipBit y) :=
    .store (.val _) (.equal (.load (.val _)) (.val _))
  have swap : Triple P (flipBit y) P := frame (flip_pair x y) made W
  refine ⟨fun test => ?_,swap.bind⟩
  have twice := swap.bind test
  rw [← seq_assoc] at twice
  let A (b : Bool) := pt y (.bool b)
  have once (b : Bool) : Triple (Atom (A b)) (flipBit y) (Atom (A (!b))) := by
    have t := flip_bit y b emp
    rwa [hsep_emp,hsep_emp] at t
  have small (b) : Upper (Atom (A b)) ⊢ᶜ Atom (A b) := upper_unique (pt_unique _ _)
  have double (b) : Triple (Upper (Atom (A b))) (flipBit y ;; flipBit y) (Atom (A b)) := by
    have t := (once b).bind (once (!b))
    rw [Bool.not_not] at t
    exact t.strengthen (small b)
  have covered : P ⊢ᶜ Upper (Atom (fun h => ∃ b, hsep (A b) (fun _ => True) h)) := by
    rintro _ ⟨s,both,cover,_⟩
    obtain ⟨u,v,rfl,yes,no⟩ := plus_iff.mp both
    apply upper_atom.mpr
    intro h i
    obtain ⟨g,f,cut,rfl,j,t⟩ := cover h i
    have cell : ∃ b, consent x y b g := by
      rcases j with l|l
      · exact ⟨true,(yes g).mp l⟩
      · exact ⟨false,(no g).mp l⟩
    obtain ⟨b,p⟩ := cell
    have l : hsep (consent x y b) W (g.join f) := ⟨_,_,cut,rfl,p,t⟩
    rw [consent,hsep_assoc] at l
    obtain ⟨a,z,sep,e,w,_⟩ := l
    exact ⟨b,a,z,sep,e,w,trivial⟩
  have unchanged := (replace_local (A := A) (B := A) (.seq made made) .skip
    double (fun b => (skip_spec _).strengthen (small b)) covered k).mp twice
  apply unchanged.congr
  intro _ _ h _
  funext a o
  exact propext (seq_single _ (fun _ => Iff.rfl) o)


theorem audited_authorize_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      auditedLog x y (.loc (ι 2)) (authorize x y)) :=
  auditedLog_source authorize_source (fun i => if i = 0 then 0 else 1)

theorem audited_contrary_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      auditedLog x y (.loc (ι 2)) (flipBit y ;; authorize x y)) :=
  auditedLog_source contrary_source (fun i => if i = 0 then 0 else 1)

theorem authorize_at (q r : Loc) (b : Bool) :
    let x := Value.loc q
    let y := Value.loc r
    Triple (Atom (consent x y b)) (authorize x y)
      (Upper (Atom (fun g => releasable x y g ∧ g.get q = some (.bool b)))) := by
  intro x y
  have test : Atom (consent x y b) ⊢ᶜ
      Upper (Atom (fun h => load (val y) h = some (.bool b))) :=
    fun _ m => upper_atom.mpr fun h i => load_cell ((m h).mp i)
  have narrow : Atom (consent x y b) ⊢ᶜ Upper (Atom (consent x y b)) :=
    fun s m => ⟨s,Group.incl_refl _,m⟩
  cases b
  · apply branch_no test
    have finish := assign_upper x y (.bool false) emp (d := val x)
      (e := val (.bool false)) (fun _ _ => ⟨rfl,rfl⟩)
    rw [hsep_emp,hsep_emp] at finish
    apply (((dispose_upper y (.bool false) (pt x y)).bind finish).strengthen narrow).weaken
    exact fun _ m => upper_atom.mpr fun _ i =>
      ⟨.inl (upper_atom.mp m i),load_one (upper_atom.mp m i)⟩
  · apply branch_yes test
    have update := assign_upper x y (.bool true) (pt y (.bool true)) (d := val x)
      (e := val (.bool true)) (fun _ _ => ⟨rfl,rfl⟩)
    rw [hsep_comm (pt x y)] at update
    apply (update.strengthen narrow).weaken
    exact fun _ m => upper_atom.mpr fun _ i =>
      ⟨.inr ⟨.bool true,upper_atom.mp m i⟩,load_cell (upper_atom.mp m i)⟩

/-- Even quantification over all public postconditions cannot certify
the association from one pooled test. The opening allocation precedes
the corruption of the bit. This is *not* equality at each input. -/
theorem consent_pooled (q r d : Loc) (old : Value Loc) (R : HCtx Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let P := Plus (Atom (consent x y true)) (Atom (consent x y false))
    let I := Resource (pt z old) P
    Triple I (auditedLog x y z (authorize x y)) R ↔
      Triple I (auditedLog x y z (flipBit y ;; authorize x y)) R := by
  intro x y z P I
  have ok : Triple P (authorize x y) (Upper (Atom (releasable x y))) := by
    apply ((authorize_at q r true).plus (authorize_at q r false)).weaken
    intro _ m
    apply upper_atom.mpr
    intro _ i
    exact (upper_atom.mp (plus_upper_iff.mp m).1 i).elim And.left And.left
  have made := authorize_source.program (fun i => if i = 0 then q else r)
  have inv := flipBit_source.program (fun _ => r)
  refine (audit_open_iff d old made ok).trans (Iff.trans ?_
    (audit_open_iff d old (.seq inv made) ((flip_pair x y).bind ok)).symm)
  rw [seq_assoc]
  exact (flip_before x y _ _).symm


theorem consent_ready (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) (b : Bool) :
    ∃ s, Resource (pt (.loc d) old) (Atom (consent (.loc q) (.loc r) b)) s := by
  let l := Heap.cell r (.bool b)
  let m := Heap.cell q (.loc r)
  let f := Heap.cell d old
  have holds : consent (.loc q) (.loc r) b (l.join m) :=
    ⟨l,m,cell_disjoint qr.symm _ _,rfl,by simp [l],by simp [m]⟩
  have one : Atom (consent (.loc q) (.loc r) b) (Group.one (l.join m)) :=
    upper_unique (cell_unique _ _ (pt_unique _ _)) (upper_atom.mpr (by rintro _ rfl; exact holds))
  have cut : (l.join m).disj f :=
    ((Heap.disj_join ..).mpr ⟨cell_disjoint rd.symm _ _,cell_disjoint qd.symm _ _⟩).symm
  refine ⟨Group.one ((l.join m).join f),_,one,?_,?_⟩
  · rintro _ rfl
    exact ⟨_,f,cut,rfl,rfl,by simp [f]⟩
  · rintro _ rfl
    exact ⟨f,cut,by simp [f],rfl⟩

/-- Each individual consent class is realizable. The wrong
implementation produces the opposite decision on every such test. -/
theorem consent_separates (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d)
    (old : Value Loc) (b : Bool) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let I := Resource (pt z old) (Atom (consent x y b))
    let out := fun v => Resource (pt z (.bool v)) (recorded x)
    let wrong := auditedLog x y z (flipBit y ;; authorize x y)
    Triple I (auditedLog x y z (authorize x y)) (out b) ∧
      Triple I wrong (out (!b)) ∧ ¬ Triple I wrong (out b) := by
  intro x y z I out wrong
  have pc := authorize_source.program (fun i => if i = 0 then q else r)
  have flip := flipBit_source.program (fun _ => r)
  have inverted : Triple I wrong (out (!b)) :=
    audited_fixed d old (!b) (.seq flip pc) ((flip_bit y b (pt x y)).bind (authorize_at q r (!b)))
  refine ⟨audited_fixed d old b pc (authorize_at q r b),inverted,?_⟩
  intro good
  obtain ⟨s,input⟩ := consent_ready qr qd rd old b
  obtain ⟨u,_,p,n⟩ := (good.both inverted).run (spread_sees _) input
  obtain ⟨h,i⟩ := u.live
  have eq := (decision_read p i).symm.trans (decision_read n i)
  cases b <;> cases eq

/-- The exact pooled test is inhabited and both implementations
really produce both decisions, each with its own retry guarantee. -/
theorem consent_both (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (old : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let I := Resource (pt z old) (Plus (Atom (consent x y true)) (Atom (consent x y false)))
    let out := fun b => Resource (pt z (.bool b)) (recorded x)
    let both := Plus (out true) (out false)
    (∃ s, I s) ∧ Triple I (auditedLog x y z (authorize x y)) both ∧
      Triple I (auditedLog x y z (flipBit y ;; authorize x y)) both := by
  intro x y z I out both
  have test : Triple I (auditedLog x y z (authorize x y)) both := by
    unfold I
    rw [resource_plus]
    exact (consent_separates qr qd rd old true).1.plus (consent_separates qr qd rd old false).1
  refine ⟨?_,test,(consent_pooled q r d old both).mp test⟩
  obtain ⟨s,l⟩ := consent_ready qr qd rd old true
  obtain ⟨u,k⟩ := consent_ready qr qd rd old false
  unfold I
  rw [resource_plus]
  exact ⟨s.union u,plus_iff.mpr ⟨s,u,rfl,l,k⟩⟩

end
end CSL.Cmd.Settlement
