import CSL.CommandIndirect
import CSL.CommandDispatch

/-! A concrete implementation of the ledger indirection. The service
only receives p and a. The entry d is used by the credit branch alone. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c k : Cmd Loc}
  (s p a q d r : Value Loc) (n j : Int) (b m : Bool)

def forward (s p q d : Value Loc) (c k : Cmd Loc) : Cmd Loc := [cmd|
  ((if: *s then {c} else {k}) ;;
    (if: *q then **d := **d + **p else skip)) ;;
  free(*p) ;; *p := #()]

theorem forward_source {c k : (Fin 2 → Loc) → Cmd Loc}
    (left : Source c) (right : Source k) :
    Source (fun κ : Fin 5 → Loc =>
      let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
      forward (.loc (κ 0)) (.loc (κ 1)) (.loc (κ 3)) (.loc (κ 4))
        (c (κ ∘ w)) (k (κ ∘ w))) := by
  let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
  have x := left.reindex w
  have y := right.reindex w
  unfold forward
  cmd_source

theorem forward_spec (pc : Program c) (pk : Program k)
    (provider : Triple (Atom (request p a n)) (cond m c k)
      (Upper (Atom (ticket p a n)))) :
    Triple (Upper (Atom (hsep (pt d r) (order s p a q r n j b m))))
      (forward s p q d c k) (Atom (hsep (pt d r) (order s p a q r n (j+n) b m))) := by
  let read := [operand| *d]
  let rest := fun dest : Expr Loc =>
    branch (load (val q))
      (store dest (arith (· + ·) (load dest) [operand| **p])) Cmd.skip ;;
      [cmd| free(*p) ;; *p := #()]
  have legal : Program (rest (val r)) :=
    .seq (.branch (.load (.val _)) (.store (.val _)
      (.arith _ (.load (.val _)) (.load (.load (.val _))))) .skip)
      (.seq (.free (.load (.val _))) (.store (.val _) (.val _)))
  have same (h f : Heap Loc) (sep : h.disj f) (owned : pt d r f) :
      rest read (h.join f) = rest (val r) (h.join f) := by
    rw [Heap.join_comm sep]
    have hit : read (f.join h) = some r := load_cell
      (F := fun _ => True) ⟨_,_,sep.symm,rfl,owned,trivial⟩
    have amount : load read (f.join h) = load (val r) (f.join h) := by
      rw [load,hit]; rfl
    have effect : store read (arith (· + ·) (load read) [operand| **p]) (f.join h) =
        store (val r) (arith (· + ·) (load (val r)) [operand| **p]) (f.join h) := by
      funext α z
      simp only [store,slot,arith,amount,hit,val]
    simp only [rest,seq,branch,effect]
  have via := postVia_spec s p a q r n j b m (by cases m <;> assumption) provider
  unfold postVia settle at via
  rw [seq_assoc] at via
  have keep := frame_suffix (.branch (.load (.val s)) pc pk) legal
    (via.weaken (Q' := Upper (Atom (order s p a q r n (j+n) b m)))
      (fun u g => ⟨u,Group.incl_refl u,g⟩)) same
  rw [resource_upper_atom,resource_upper_atom,hsep_comm _ (pt d r),
    hsep_comm _ (pt d r)] at keep
  unfold forward
  rw [seq_assoc]
  exact keep.weaken (upper_unique (cell_unique _ _ (order_single _ _ _ _ _ _ _ _ _)))

private theorem dispatch_ticket (prog : Program (cond m c k))
    (provider : Triple (Atom (request p a n)) (cond m c k)
      (Upper (Atom (ticket p a n)))) :
    let F := hsep (pt s (.bool m)) (pt q (.bool b))
    Triple (Upper (Atom (hsep (request p a n) F))) [cmd| if: *s then {c} else {k}]
      (Upper (Atom (hsep (ticket p a n) F))) := by
  intro F
  have prep := branch_owned (c := c) (d := k) (F := F) (P := Upper (Atom (request p a n)))
    m (.load (.val s)) (fun _ t => load_cell t) prog
    (provider.strengthen (upper_unique (cell_unique _ _ (pt_unique _ _))))
  rwa [resource_upper_atom,resource_upper_atom] at prep

private theorem read_decision {s q : Value Loc} {b m : Bool} {g : Heap Loc} {G : HProp Loc}
    (cells : hsep G (hsep (pt s (.bool m)) (pt q (.bool b))) g) :
    load (val q) g = some (.bool b) := by
  rw [hsep_comm,hsep_comm (pt s _),hsep_assoc] at cells
  exact load_cell cells

/-- A declined request needs no address table or ledger at all.
Even if a temporary object is allocated at d, the unselected credit
branch will never dereference it. -/
theorem forward_declined (prog : Program (cond m c k))
    (provider : Triple (Atom (request p a n)) (cond m c k)
      (Upper (Atom (ticket p a n)))) :
    Triple (Upper (Atom (order s p a q d n 0 false m)))
      (forward s p q d c k) (Atom (order s p a q d n 0 false m)) := by
  let F := hsep (pt s (.bool m)) (pt q (.bool false))
  have prep := dispatch_ticket s p a q n false m prog provider
  have guard : Upper (Atom (hsep (ticket p a n) F)) ⊢ᶜ
      Upper (Atom (fun h => load (val q) h = some (.bool false))) :=
    fun _ v => upper_atom.mpr (fun _ x => read_decision (upper_atom.mp v x))
  have pass := branch_no (c := [cmd| **d := **d + **p]) guard (skip_spec _)
  have finish := close p a n F
  rw [resource_upper_atom] at finish
  have whole := (prep.bind pass).bind finish
  apply Triple.weaken _ (order_unique s p a q d n 0 false m)
  simp only [order,decision,Bool.false_eq_true,↓reduceIte,hsep_emp,
    hsep_swap (pt s _) (request p a n)]
  exact whole

private theorem find_pointer {i t : Loc} {v w : Value Loc} {h : Heap Loc} {F : HProp Loc}
    (part : hsep (pt v w) F h) (hit : h.get i = some (.loc t))
    (excluded : v ≠ .loc i ∨ w ≠ .loc t) : ∃ g, F g ∧ g.get i = some (.loc t) := by
  obtain ⟨_,g,_,rfl,⟨x,rfl,rfl⟩,u⟩ := part
  by_cases di : i = x
  · subst x
    have e := (Heap.join_owned (Heap.get_cell i w) (f := g)).symm.trans hit
    exact (excluded.resolve_left (fun bad => bad rfl) (Option.some.inj e)).elim
  · refine ⟨g,u,?_⟩
    simpa [Heap.join,Heap.cell,Heap.get_other _ _ di] using hit

/-- With only a request, a switch and a positive decision, any
provider meeting the contract leaves precisely one pointer *slot*.
Allocating the copy at the missing descriptor would put an integer
there. It cannot make this credit succeed. -/
theorem forward_missing {i : Loc} (diff : p ≠ .loc i) (prog : Program (cond m c k))
    (provider : Triple (Atom (request p a n)) (cond m c k)
      (Upper (Atom (ticket p a n)))) {h : Heap Loc}
    (input : hsep (request p a n) (hsep (pt s (.bool m)) (pt q (.bool true))) h)
    (α : Allocator Loc) (z) :
    forward s p q (.loc i) c k h α z ↔ z = none := by
  let F := hsep (pt s (.bool m)) (pt q (.bool true))
  have prep := dispatch_ticket s p a q n true m prog provider
  obtain ⟨u,out,t⟩ := prep.test α h (upper_atom.mpr (by rintro _ rfl; exact input))
  let tail := [cmd| (if: *q then **#(Value.loc i) := **#(Value.loc i) + **p else skip) ;;
    free(*p) ;; *p := #()]
  have fails (g) (v : u.has g) : tail g α z ↔ z = none := by
    have cells := upper_atom.mp t v
    have yes := read_decision cells
    have absent (x) : g.get i ≠ some (.loc x) := by
      intro hit
      obtain ⟨y,f,sep,rfl,⟨w,parts⟩,flag⟩ := cells
      have all : hsep (hsep (pt p w) (hsep (pt w (.int n)) (pt a (.int n)))) F
          (y.join f) := ⟨y,f,sep,rfl,parts,flag⟩
      simp only [hsep_assoc] at all
      obtain ⟨_,m1,h1⟩ := find_pointer all hit (.inl diff)
      obtain ⟨_,m2,h2⟩ := find_pointer m1 h1 (.inr (by simp))
      obtain ⟨_,m3,h3⟩ := find_pointer m2 h2 (.inr (by simp))
      obtain ⟨_,m4,h4⟩ := find_pointer m3 h3 (.inr (by simp))
      rw [← hsep_emp (pt q _)] at m4
      obtain ⟨_,rfl,h5⟩ := find_pointer m4 h4 (.inr (by simp))
      contradiction
    have invalid : slot (load (val (.loc i))) g = none := by
      change (do
        let .loc y ← g.get i | none
        let _ ← g.get y
        return y) = none
      cases ptr : g.get i with
      | none => rfl
      | some w => cases w with
        | loc x => exact (absent x ptr).elim
        | _ => rfl
    have storeFail (x) :
        [cmd| **#(Value.loc i) := **#(Value.loc i) + **p] g α x ↔ x = none := by
      simp [store,invalid]
    unfold tail
    rw [seq,extend_apply,Outcome.bind_mem]
    simp only [branch,yes,storeFail]
    simp
  unfold forward
  rw [seq_assoc,seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨e,_⟩|⟨g,call,later⟩)
    · exact e
    · exact (fails g ((out.mem g).mp call)).mp later
  · intro eq
    obtain ⟨g,live⟩ := u.live
    exact .inr ⟨g,(out.mem g).mpr live,(fails g live).mpr eq⟩

private theorem erase_credit {i t : Loc} {g : Heap Loc} {w : Value Loc}
    (whereTo : g.get i = some (.loc t)) (content : g.get t = some w)
    (e : Expr Loc) {v : Value Loc} (eval : e g = some v) (diff : i ≠ t) :
    (store (load (val (.loc i))) e ;; free (load (val (.loc i)))) g =
      free (load (val (.loc i))) g := by
  funext α z
  simp [seq,extend_apply,Outcome.bind_mem,store,free,slot,load,val,eval,whereTo,content,
    Heap.get_other _ _ diff]

/-- If d aliases the output handle p, an approved update succeeds
but changes only the scratch cell, which is then immediately freed.
Any actual ledger kept separately by the caller is unchanged. -/
theorem forward_alias (prog : Program (cond m c k))
    (provider : Triple (Atom (request p a n)) (cond m c k)
      (Upper (Atom (ticket p a n)))) :
    let A := hsep (request p a n) (hsep (pt s (.bool m)) (pt q (.bool true)))
    Triple (Upper (Atom A)) (forward s p q p c k) (Atom A) := by
  intro A
  let F := hsep (pt s (.bool m)) (pt q (.bool true))
  have prep := dispatch_ticket s p a q n true m prog provider
  have finish := close p a n F
  rw [resource_upper_atom] at finish
  unfold forward
  rw [seq_assoc]
  refine prep.bind ((finish.congr ?_).weaken ?_)
  · intro u t g j
    have cells := upper_atom.mp t j
    have yes := read_decision cells
    obtain ⟨x,f,sep,rfl,⟨w,ticketCells⟩,flag⟩ := cells
    have all : hsep (hsep (pt p w) (hsep (pt w (.int n)) (pt a (.int n)))) F
        (x.join f) := ⟨x,f,sep,rfl,ticketCells,flag⟩
    obtain ⟨_,_,_,_,hp,_,_,_,_,hw,_⟩ := ticketCells
    obtain ⟨i,rfl⟩ := pt_address hp
    obtain ⟨y,rfl⟩ := pt_address hw
    rw [hsep_assoc] at all
    have pointer : (x.join f).get i = some (.loc y) := load_cell all
    rw [hsep_assoc,hsep_swap] at all
    have value : (x.join f).get y = some (.int n) := load_cell all
    have ne : i ≠ y := by rintro rfl; rw [pointer] at value; cases value
    have written := erase_credit pointer value [operand| **#(Value.loc i) + **#(Value.loc i)]
      (v := .int (n+n)) (by simp [arith,load,val,pointer,value]) ne
    have drop :
        ([cmd| if: *q then **#(Value.loc i) := **#(Value.loc i) + **#(Value.loc i) else skip] ;;
          free (load (val (.loc i)))) (x.join f) =
          free (load (val (.loc i))) (x.join f) := by
      rw [seq,branch,yes]
      exact written
    rw [← seq_assoc,seq,seq,drop]
  · unfold A request
    rw [hsep_assoc]
    exact upper_unique (cell_unique _ _ (cell_unique _ _
      (cell_unique _ _ (pt_unique _ _))))

end
end CSL.Cmd.Settlement
