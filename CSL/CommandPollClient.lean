import CSL.CommandDeadline
import CSL.CommandDispatch

/-! The decision and its delay are read together. The selected
service gets the invoice and the ledger. The two polling cells
are private to the caller and disappear after dispatch. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {P : HCtx Loc} {F G : HProp Loc}
  {yes no ask : Cmd Loc} (q d : Value Loc) (L : Nat)

def finish (q d : Value Loc) (L : Nat) (yes no : Cmd Loc) : Cmd Loc := [cmd|
  (if: (if: *d < #(Value.int L) then *q else #false) then {yes} else {no}) ;;
  free(q) ;; free(d)]

theorem finish_source {n : Nat} {c k : (Fin n → Loc) → Cmd Loc}
    (left : Source c) (right : Source k) (i j : Fin n) :
    Source (fun ι => finish (.loc (ι i)) (.loc (ι j)) L (c ι) (k ι)) := by
  unfold finish
  cmd_source

/-- Only the guard and ownership needed by cleanup are observable
at this cut. In particular, a late reply need not be a Boolean. -/
def selected (q d : Value Loc) (L : Nat) (b : Bool) : HProp Loc := fun h =>
  (∃ x y, hsep (pt q x) (pt d y) h) ∧
  [operand| if: *d < #(Value.int L) then *q else #false] h = some (.bool b)

/-- The client can state the whole guard contract with ordinary
points-to assertions. No ghost evaluation result is needed. -/
theorem selected_cells (b : Bool) (h : Heap Loc) :
    selected q d L b h ↔ ∃ (i : Int) (x : Value Loc),
      hsep (pt q x) (pt d (.int i)) h ∧ (if i < (L : Int) then x = .bool b else b = false) := by
  have read (x : Value Loc) (i : Int) (m : hsep (pt q x) (pt d (.int i)) h) :
      [operand| if: *d < #(Value.int L) then *q else #false] h = some (.bool b) ↔
      (if i < (L : Int) then x = .bool b else b = false) := by
    have u := load_cell m
    rw [hsep_comm] at m
    by_cases t : i < (L : Int) <;> simp [select,less,val,u,load_cell m,t,eq_comm]
  constructor
  · rintro ⟨⟨x,y,m⟩,t⟩
    cases y with
    | int i => exact ⟨i,x,m,(read x i m).mp t⟩
    | _ =>
      rw [hsep_comm] at m
      simp [select,less,val,load_cell m] at t
  · rintro ⟨i,x,m,t⟩
    exact ⟨⟨_,_,m⟩,(read x i m).mpr t⟩

private theorem clear :
    Triple (Upper (Atom (fun h => ∃ x y, hsep (pt q x) (pt d y) h)))
      [cmd| free(q) ;; free(d)] (Upper (Atom emp)) := by
  apply upper_exists
  intro x
  apply upper_exists
  intro y
  have last := dispose_upper d y emp
  rw [hsep_emp] at last
  exact (dispose_upper q x _).bind last

theorem selected_record {i : Nat} {w : Value Loc} {h} {b} (m : record q d i w h) :
    selected q d L b h ↔ (if i < L then w else Value.bool false) = .bool b := by
  have own : ∃ x y, hsep (pt q x) (pt d y) h := ⟨_,_,m⟩
  have flag := load_cell m
  rw [record,hsep_comm] at m
  by_cases e : i < L <;> simp [selected,own,select,less,val,load_cell m,flag,e]

theorem due_selected (b : Bool) (h) (m : due q d L b h) : selected q d L b h := by
  obtain ⟨i,x,rfl,v⟩ := m
  apply (selected_record q d L v).mpr
  by_cases e : i < L <;> simp [e]

theorem due_disjoint {h : Heap Loc}
    (y : hsep F (due q d L true) h) (n : hsep G (due q d L false) h) : False := by
  let test := [operand| if: *d < #(Value.int L) then *q else #false]
  have read : ReadOnly test := .select (.less (.load (.val _)) (.val _)) (.load (.val _)) (.val _)
  have whole (D : HProp Loc) (b : Bool) (m : hsep D (due q d L b) h) :
      test h = some (.bool b) := by
    rw [hsep_comm] at m
    obtain ⟨x,f,u,rfl,p,_⟩ := m
    exact read.frame u (due_selected q d L b _ p).2
  have t := (whole F true y).symm.trans (whole G false n)
  cases t

/-- Only the selected service needs to be safe on F. The proof reads
the test from the frame and releases it after the action. -/
theorem finish_selected (b : Bool) (prog : Program (cond b yes no))
    (service : Triple (Upper (Atom F)) (cond b yes no) (Upper (Atom G))) :
    Triple (Upper (Atom (hsep F (selected q d L b)))) (finish q d L yes no) (Upper (Atom G)) := by
  let test := [operand| if: *d < #(Value.int L) then *q else #false]
  have read : ReadOnly test := .select (.less (.load (.val _)) (.val _)) (.load (.val _)) (.val _)
  have action := branch_owned (F := selected q d L b) b read (fun _ u => u.2) prog service
  rw [resource_upper_atom,resource_upper_atom] at action
  have release := frame (clear q d)
    (.seq (.free (.val _)) (.free (.val _))) G
  rw [resource_upper_atom,resource_upper_atom,hsep_comm emp,hsep_emp,hsep_comm] at release
  apply action.bind
  apply release.strengthen
  intro s m
  apply upper_atom.mpr
  intro h t
  obtain ⟨g,f,d,rfl,x,y⟩ := upper_atom.mp m t
  exact ⟨g,f,d,rfl,x,y.1⟩

theorem finish_spec (b : Bool) (prog : Program (cond b yes no))
    (service : Triple (Upper (Atom F)) (cond b yes no) (Upper (Atom G))) :
    Triple (Upper (Atom (hsep F (due q d L b)))) (finish q d L yes no) (Upper (Atom G)) := by
  apply (finish_selected q d L b prog service).strengthen
  intro s m
  apply upper_atom.mpr
  intro h t
  obtain ⟨f,g,z,rfl,x,y⟩ := upper_atom.mp m t
  exact ⟨f,g,z,rfl,x,due_selected q d L b _ y⟩

/-- The prefix below is measured in the actual caller footprint.
This is not a converse to removing an arbitrary frame. -/
theorem finish_iff {K : HProp Loc}
    (cover : Triple P ask (Upper (Atom (hsep F (replies q d (fun _ _ => True))))))
    (y : Triple (Upper (Atom (hsep F (due q d L true)))) (finish q d L yes no) (Atom G))
    (n : Triple (Upper (Atom (hsep F (due q d L false)))) (finish q d L yes no) (Atom K))
    (separate : ∀ h, G h → K h → False) :
    Triple P (ask ;; finish q d L yes no) (Plus (Atom G) (Atom K)) ↔
    Triple P ask (Plus (Upper (Atom (hsep F (due q d L true))))
      (Upper (Atom (hsep F (due q d L false))))) := by
  apply prefix_atom_iff _ y n separate
  apply cover.weaken
  intro u m
  apply upper_atom.mpr
  intro h z
  obtain ⟨x,f,k,rfl,p,i,b,_,v⟩ := upper_atom.mp m z
  cases e : if i < L then b else false with
  | false => exact .inr ⟨x,f,k,rfl,p,i,b,e,v⟩
  | true => exact .inl ⟨x,f,k,rfl,p,i,b,e,v⟩

/-- A local polling contract is sufficient for any additional caller
state. The allocation policy is supplied by the caller's execution. -/
theorem link {A B : HProp Loc} (prog : Program ask)
    (responses : Triple (Atom (record q d 0 .unit)) ask
      (Plus (Upper (Atom A)) (Upper (Atom B))))
    {Q R : HCtx Loc}
    (y : Triple (Upper (Atom (hsep F A))) (finish q d L yes no) Q)
    (n : Triple (Upper (Atom (hsep F B))) (finish q d L yes no) R) :
    Triple (Upper (Atom (hsep F (record q d 0 .unit))))
      (ask ;; finish q d L yes no) (Plus Q R) := by
  have prep := frame (responses.strengthen (upper_unique
    (cell_unique _ _ (pt_unique _ _)))) prog F
  simp only [resource_plus,resource_upper_atom,hsep_comm (record _ _ _ _) F,
    hsep_comm A F,hsep_comm B F] at prep
  exact prep.bind (y.plus n)

/-- With all the marginal guarantees, the one missing fact is a
single timely approval in the actual caller context. -/
theorem timely_iff {K : HProp Loc}
    (shape : Triple P ask (Resource F (marginals q d)))
    (y : Triple (Upper (Atom (hsep F (due q d L true)))) (finish q d L yes no) (Atom G))
    (n : Triple (Upper (Atom (hsep F (due q d L false)))) (finish q d L yes no) (Atom K))
    (separate : ∀ h, G h → K h → False) :
    Triple P (ask ;; finish q d L yes no) (Plus (Atom G) (Atom K)) ↔
      Triple P ask (Lower (Upper (Atom (hsep F (due q d L true))))) := by
  have cover : Triple P ask
      (Upper (Atom (hsep F (replies q d (fun _ _ => True))))) := by
    rw [hsep_comm,← resource_upper_atom]
    apply shape.weaken
    rintro u ⟨s,m,i,j⟩
    exact ⟨s,m.1,i,j⟩
  rw [finish_iff q d L cover y n separate]
  refine ⟨fun t => t.weaken (fun _ m => (plus_upper_iff.mp m).2.1),fun t => ?_⟩
  apply (t.both shape).weaken
  rintro u ⟨hit,s,m,i,j⟩
  apply plus_upper_iff.mpr
  refine ⟨upper_atom.mpr ?_,hit,?_⟩
  · intro g t
    obtain ⟨x,f,b,rfl,k,p⟩ := i g t
    obtain ⟨l,w,_,v⟩ := upper_atom.mp m.1 k
    cases e : if l < L then w else false with
    | false => exact .inr ⟨f,x,b.symm,Heap.join_comm b,p,l,w,e,v⟩
    | true => exact .inl ⟨f,x,b.symm,Heap.join_comm b,p,l,w,e,v⟩
  · obtain ⟨g,k,w,v⟩ := lower_upper_atom.mp (m.2.1 L)
    obtain ⟨f,b,p,t⟩ := j g k
    exact lower_upper_atom.mpr ⟨_,t,f,g,b.symm,Heap.join_comm b,p,L,w,by simp,v⟩

end
end CSL.Cmd.Poll
