import CSL.CommandPollWorkspace

/-! A named source implementation of the two-slot adapter.
The body repeatedly loads the two descriptor cells. It does not
save either temporary address in an implicit environment. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {start T L : Nat}

def wire {A : Type} (q d a r : A) (i : Fin 4) : A :=
  if i = 0 then q else if i = 1 then d else if i = 2 then a else r

def through (start T L : Nat) (ι : Fin 4 → Loc) : Cmd Loc :=
  let q := Value.loc (ι 0)
  let d := Value.loc (ι 1)
  let a := Value.loc (ι 2)
  let r := Value.loc (ι 3)
  [cmd|
    (while: (if: **d < #(Value.int T) then (**q == #()) else #false) do
      (if: **d < #(Value.int start) then (**d := **d + 1)
        else choose((**q := #true),(**d := **d + 1)))) ;;
    (if: (if: **d < #(Value.int L) then **q else #false)
      then (*a := alloc(*a) ;; *r := *r + **a ;; free(*a) ;; free(a))
      else free(a)) ;;
    free(*q) ;; free(*d)]

def managed (start T L : Nat) (ι : Fin 4 → Loc) : Cmd Loc :=
  let q := Value.loc (ι 0)
  let d := Value.loc (ι 1)
  [cmd| *q := alloc(*q) ;; *d := alloc(*d) ;; {through start T L ι} ;; *d := 0 ;; *q := #()]

theorem managed_source (start T L : Nat) : Source (managed (Loc := Loc) start T L) := by
  unfold managed through
  cmd_source

theorem through_call (ι : Fin 4 → Loc) (x y : Loc) {f : Heap Loc}
    (pin : hsep (pt (.loc (ι 0)) (.loc x)) (pt (.loc (ι 1)) (.loc y)) f) :
    agrees f (limited start T L (wire x y (ι 2) (ι 3))) (through start T L ι) := by
  have q (h : Heap Loc) (_ : h.disj f) : (h.join f).get (ι 0) = some (.loc x) := by
    rw [Heap.join_comm ‹h.disj f›]
    exact Heap.join_owned (load_cell pin)
  have d (h : Heap Loc) (_ : h.disj f) : (h.join f).get (ι 1) = some (.loc y) := by
    rw [Heap.join_comm ‹h.disj f›]
    rw [hsep_comm] at pin
    exact Heap.join_owned (load_cell pin)
  unfold limited collect finish bounded attempt through
  simp only [show wire x y (ι 2) (ι 3) 0 = x from rfl,show wire x y (ι 2) (ι 3) 1 = y from rfl,
    show wire x y (ι 2) (ι 3) 2 = ι 2 from rfl,show wire x y (ι 2) (ι 3) 3 = ι 3 from rfl]
  apply agrees_seq
  · repeat' first | apply Program.loop | apply Program.either | constructor
  · apply agrees_loop
    · intro h s; simp [select,less,load,equal,val,q h s,d h s]
    · repeat' constructor
    · repeat' first | apply Program.either | constructor
    · apply agrees_branch
      · intro h s; simp [less,load,val,d h s]
      · repeat' constructor
      · intro h a s _; funext z; simp [store,slot,val,arith,load,d h s]
      · intro h a s _
        funext z
        apply propext
        rw [either_eval,either_eval]
        simp [store,slot,val,arith,load,q h s,d h s]
  · apply agrees_seq
    · repeat' constructor
    · apply agrees_branch
      · intro h s; simp [select,less,load,val,q h s,d h s]
      · repeat' constructor
      · exact fun _ _ _ _ => rfl
      · exact fun _ _ _ _ => rfl
    · apply agrees_seq
      · repeat' constructor
      · intro h a s _; funext z; simp [free,slot,val,load,q h s]
      · intro h a s _; funext z; simp [free,slot,val,load,d h s]


private theorem reset_pair (q d x y : Value Loc) (P : HCtx Loc) :
    Triple (Resource (hsep (pt q x) (pt d y)) P) [cmd| *d := 0 ;; *q := #()]
      (Resource (record q d 0 .unit) P) := by
  have left := reset_slot d y (.int 0) (Resource (pt q x) P)
  have right := reset_slot q x .unit (Resource (pt d (.int 0)) P)
  rw [resource_comp,resource_comp,hsep_comm (pt d y),hsep_comm (pt d (.int 0))] at left
  rw [resource_comp,resource_comp] at right
  exact left.bind right

/-- No existential choice of the implementation is needed in this
statement. It applies to the explicit managed program above. -/
theorem managed_spec (lt : start < L) (le : L ≤ T) (ι : Fin 4 → Loc) (v k : Int) :
    let slots := record (.loc (ι 0)) (.loc (ι 1)) 0 .unit
    let r := Value.loc (ι 3)
    Triple (Upper (Atom (hsep slots (hsep (pt (.loc (ι 2)) (.int v)) (pt r (.int k))))))
      (managed start T L ι)
      (Plus (Atom (hsep slots (pt r (.int (k+v))))) (Atom (hsep slots (pt r (.int k))))) := by
  intro slots r
  let q := Value.loc (ι 0)
  let d := Value.loc (ι 1)
  let D := hsep (pt (.loc (ι 2)) (.int v)) (pt r (.int k))
  let Q := Plus (Atom (pt r (.int (k+v)))) (Atom (pt r (.int k)))
  unfold managed
  rw [show slots = hsep (pt q .unit) (pt d (.int 0)) from rfl,hsep_assoc]
  refine (allocate_then q .unit .unit _ (e := load (val q)) (fun _ m => load_cell m)
    ?_).weaken fusion_plus_atom
  intro x
  rw [hsep_swap (pt (.loc x) _) (pt d _),hsep_swap _ (pt d _)]
  refine (allocate_then d (.int 0) (.int 0) _ (e := load (val d)) (fun _ m => load_cell m)
    ?_).weaken fusion_plus_atom
  intro y
  let θ := wire x y (ι 2) (ι 3)
  let F := hsep (pt q (.loc x)) (pt d (.loc y))
  have call : Triple (Resource F (Upper (Atom (hsep D (record (.loc x) (.loc y) 0 .unit)))))
      (through start T L ι) (Resource F Q) :=
    (frame_rewrite ((limited_source start T L).program θ) (limited_call lt le θ v k)
      (fun _ m => through_call ι x y m)).1
  rw [resource_upper_atom,hsep_comm _ F,hsep_comm D,record] at call
  simp only [F,hsep_assoc] at call
  rw [hsep_swap (pt (.loc x) _) (pt (.loc y) _),hsep_swap (pt q _) (pt d _),
    hsep_swap (pt q _) (pt (.loc y) _)] at call
  exact (call.bind (reset_pair q d (.loc x) (.loc y) Q)).weaken
    (resource_plus_exact (cell_unique _ _ (pt_unique _ _)))

end
end CSL.Cmd.Poll
