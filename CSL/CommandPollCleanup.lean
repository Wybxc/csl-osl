import CSL.CommandPollPayment

/-! Work backwards from an exact final ledger. This argument uses
only the credit contract and ownership, even if the credit service
allocates. The two cleanup operations must both have succeeded. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {h g : Heap Loc} {a : Allocator Loc}
  {q d r : Loc} {op : Cmd Loc} {F : HProp Loc} {w : Value Loc}

private theorem recover_cell (p : Loc) (safe : ¬ free (val (.loc p)) h a none) :
    ∃ v u, hsep (pt (.loc p) v) (· = u) h ∧
      ∀ z, free (val (.loc p)) h a z ↔ z = some u := by
  cases e : h.get p with
  | none => exact (safe (by simp [free,slot,val,e])).elim
  | some v =>
    refine ⟨v,h.put p none,(cell_split p).mpr ⟨_,Heap.get_put ..,rfl,?_⟩,?_⟩
    · rw [Heap.put_put,Heap.put_same e]
    · intro z; simp [free,slot,val,e]

private theorem recover_cells
    (safe : ¬ [cmd| free(#(Value.loc q)) ;; free(#(Value.loc d))] h a none) :
    ∃ x y u, hsep (pt (.loc q) x) (hsep (pt (.loc d) y) (· = u)) h ∧
      ∀ z, [cmd| free(#(Value.loc q)) ;; free(#(Value.loc d))] h a z ↔ z = some u := by
  obtain ⟨x,m,f,left⟩ := recover_cell (a := a) (h := h) q
    (fun b => safe (.inl ⟨rfl,b⟩))
  rw [seq_single _ left] at safe
  obtain ⟨y,u,k,right⟩ := recover_cell d safe
  obtain ⟨i,y',sep,rfl,j,e⟩ := f
  change y' = m at e
  subst y'
  exact ⟨x,y,u,⟨i,m,sep,rfl,j,k⟩,fun z => (seq_single _ left z).trans (right z)⟩

/-- A one-cell postcondition is precise even in the presence of a
fixed arbitrary frame. It determines the complete service outcome. -/
private theorem service (prog : Program op)
    (contract : Triple (Upper (Atom F)) op (Upper (Atom (pt (.loc r) w))))
    (held : F h) (sep : h.disj g) (a : Allocator Loc) :
    ∃ u, hsep (pt (.loc r) w) (· = g) u ∧
      ∀ z, op (h.join g) a z ↔ z = some u := by
  have t := frame contract prog (· = g)
  rw [resource_upper_atom,resource_upper_atom] at t
  obtain ⟨s,out,post⟩ := t.test a (h.join g)
    (upper_atom.mpr (by rintro _ rfl; exact ⟨_,_,sep,rfl,held,rfl⟩))
  obtain ⟨u,i⟩ := s.live
  have one := upper_atom.mp post i
  refine ⟨u,one,?_⟩
  rintro (_|y)
  · exact iff_of_false out.safe (by simp)
  · rw [out.mem,Option.some.injEq]
    exact ⟨fun j => cell_unique _ _ (fun _ _ x y => x.trans y.symm)
      (upper_atom.mp post j) one,by rintro rfl; exact i⟩

private theorem same_rest {u x : Heap Loc} {v : Value Loc} {G : HProp Loc}
    (left : hsep (pt (.loc r) w) (· = x) u) (right : hsep (pt (.loc r) v) G u) :
    v = w ∧ G x := by
  obtain ⟨_,f,rfl,l⟩ := (cell_split r).mp left
  obtain ⟨y,t,m,k⟩ := (cell_split r).mp right
  have e := congrArg (fun a => Heap.get a r) (l.symm.trans k)
  simp at e
  have p := congrArg (fun a => Heap.put a r none) (l.symm.trans k)
  simp only [Heap.put_put,Heap.put_same f,Heap.put_same t] at p
  exact ⟨e.symm,p.symm ▸ m⟩

/-- A successful cleanup with only the ledger left forces the
original residual heap to consist of exactly the two work cells. -/
theorem recover_action (prog : Program op)
    (contract : Triple (Upper (Atom F)) op (Upper (Atom (pt (.loc r) w))))
    (held : hsep F (fun _ => True) h) :
    let tail := op ;; [cmd| free(#(Value.loc q)) ;; free(#(Value.loc d))]
    ¬ tail h a none → (∀ u, tail h a (some u) → ∃ v, pt (.loc r) v u) →
    (∃ x y, hsep F (hsep (pt (.loc q) x) (pt (.loc d) y)) h) ∧
      ∀ u, tail h a (some u) → pt (.loc r) w u := by
  obtain ⟨f,g,sep,rfl,m,_⟩ := held
  obtain ⟨u,kept,run⟩ := service prog contract m sep a
  intro tail
  unfold tail
  simp only [seq_single _ run]
  intro safe endAt
  obtain ⟨x,y,z,cells,finish⟩ := recover_cells safe
  obtain ⟨v,t⟩ := endAt z ((finish _).mpr rfl)
  have whole : hsep (pt (.loc q) x) (hsep (pt (.loc d) y) (pt (.loc r) v)) u := by
    obtain ⟨i,j,p,rfl,b,l,z',d,rfl,k,e⟩ := cells
    change z' = z at e
    subst z'
    exact ⟨_,_,p,rfl,b,l,z,d,rfl,k,t⟩
  rw [hsep_comm (pt (.loc d) _) (pt (.loc r) _),hsep_swap] at whole
  obtain ⟨rfl,localCells⟩ := same_rest kept whole
  refine ⟨⟨x,y,f,g,sep,rfl,m,localCells⟩,?_⟩
  intro l o
  rwa [Option.some.inj ((finish _).mp o)]

/-- Whichever guard value is observed, cleanup must have owned both
slots. Only the selected branch is run and its balance is preserved. -/
theorem recover_finish {invoice : Value Loc} {v k : Int} (L : Nat)
    (prog : Program op)
    (contract : Triple (Upper (Atom (hsep (pt invoice (.int v)) (pt (.loc r) (.int k))))) op
      (Upper (Atom (pt (.loc r) (.int (k+v))))))
    (held : hsep (hsep (pt invoice (.int v)) (pt (.loc r) (.int k))) (fun _ => True) h) :
    let check := [operand| if: *#(Value.loc d) < #(Value.int L) then *#(Value.loc q) else #false]
    let tail := finish (.loc q) (.loc d) L op [cmd| free(invoice)]
    ¬ tail h a none → (∀ u, tail h a (some u) → ∃ w, pt (.loc r) w u) →
    ∃ b : Bool, check h = some (.bool b) ∧
      (∃ x y, hsep (hsep (pt invoice (.int v)) (pt (.loc r) (.int k)))
        (hsep (pt (.loc q) x) (pt (.loc d) y)) h) ∧
      ∀ u, tail h a (some u) → pt (.loc r) (.int (if b then k+v else k)) u := by
  intro check tail safe complete
  have valid : ∃ b, check h = some (.bool b) := by
    apply Classical.byContradiction
    intro bad
    apply safe
    unfold tail finish
    rw [branch_seq]
    exact (branch_fault (e := check) (h := h) (fun b t => bad ⟨b,t⟩) ..).mpr rfl
  obtain ⟨b,t⟩ := valid
  let action := cond b op [cmd| free(invoice)]
  have act : Program action := by
    cases b
    · exact .free (.val _)
    · exact prog
  have step : Triple (Upper (Atom (hsep (pt invoice (.int v)) (pt (.loc r) (.int k)))))
      action (Upper (Atom (pt (.loc r) (.int (if b then k+v else k))))) := by
    cases b
    · exact dispose_upper invoice (.int v) _
    · exact contract
  have execute : tail h = (action ;; [cmd| free(#(Value.loc q)) ;; free(#(Value.loc d))]) h := by
    unfold tail finish
    rw [branch_seq]
    change branch check _ _ h = _
    rw [branch,t]
    cases b <;> rfl
  refine ⟨b,t,?_⟩
  rw [execute] at safe complete ⊢
  exact recover_action act step held safe complete

end
end CSL.Cmd.Poll
