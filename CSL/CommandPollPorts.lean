import CSL.CommandPollBatch

/-! The cost of keeping two live working cells in addition to the
separate invoices and ledger. This is a restriction on the chosen
implementation boundary. A plain invoice client can skip that boundary. -/
namespace CSL.Cmd.Poll
noncomputable section
open Invoices
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat}
  {p q d r : Loc} {xs : List (Loc × Int)} {h f g : Heap Loc} {w : Value Loc}

private theorem copied {α : Allocator Loc} (m : h.get p = some w)
    (run : alloc (val (.loc p)) (load (val (.loc p))) h α (some g)) :
    ∃ x, h.get x = none ∧ g.get x = some w ∧ g.get p = some (.loc x) ∧
      ∀ i v, i ≠ p → h.get i = some v → g.get i = some v := by
  simp only [alloc,slot_val p m,show load (val (.loc p)) h = some w from m] at run
  obtain ⟨x,t,e⟩ := run
  cases Option.some.inj e
  have free := α.clear t
  have ne : x ≠ p := by rintro rfl; cases m.symm.trans free
  refine ⟨x,free,by rw [Heap.get_other _ _ ne,Heap.get_put],Heap.get_put ..,?_⟩
  intro i v diff old
  have far : i ≠ x := by rintro rfl; cases old.symm.trans free
  rwa [Heap.get_other _ _ diff,Heap.get_other _ _ far]

private theorem amount_at (own : bills xs h) (p : Loc) (mem : p ∈ xs.map Prod.fst) :
    ∃ v : Int, h.get p = some (.int v) := by
  induction xs generalizing h with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    obtain ⟨f,e,m,rfl⟩ := (cell_split a).mp own
    simp only [List.map_cons,List.mem_cons] at mem
    rcases mem with rfl|i
    · exact ⟨_,Heap.get_put ..⟩
    · obtain ⟨z,t⟩ := ih m i
      have ne : p ≠ a := by rintro rfl; cases t.symm.trans e
      exact ⟨_,(Heap.get_other _ _ ne).trans t⟩

private theorem outside {k : Int}
    (m : hsep (record (.loc q) (.loc d) 0 .unit) (pt (.loc r) (.int k)) g)
    (x : Loc) (a : x ≠ q) (b : x ≠ d) (c : x ≠ r) : g.get x = none := by
  rw [record,hsep_assoc] at m
  obtain ⟨_,_,t,rfl⟩ := (cell_split q).mp m
  obtain ⟨_,_,u,rfl⟩ := (cell_split d).mp t
  rw [pt_loc] at u
  rw [u,Heap.get_other _ _ a,Heap.get_other _ _ b]
  exact Heap.get_other _ _ c

/-- The two descriptor updates are prescribed. Any source suffix
that can finish with only the restored slots and a changed balance
must have a distinct access path for each payload live at that cut. -/
theorem opening_cost {k k' : Int} {c : (Fin n → Loc) → Cmd Loc} {ι : Fin n → Loc}
    (distinct : (q :: d :: r :: xs.map Prod.fst).Nodup) (change : k' ≠ k) (src : Source c) :
    let slots := record (.loc q) (.loc d) 0 .unit
    let beginCall := [cmd| *#(Value.loc q) := alloc(*#(Value.loc q)) ;;
      *#(Value.loc d) := alloc(*#(Value.loc d)) ;; {c ι}]
    Triple (Upper (Atom (hsep slots (hsep (pt (.loc r) (.int k)) (bills xs))))) beginCall
      (Lower (Atom (hsep slots (pt (.loc r) (.int k'))))) →
    xs.length + 3 ≤ n := by
  intro slots beginCall service
  obtain ⟨h,m⟩ := (batch_live_iff q d r xs k).mpr distinct
  obtain ⟨s,out,t,sub,res⟩ := service.test .allFree h
    (upper_atom.mpr (by rintro _ rfl; exact m))
  obtain ⟨g,j⟩ := t.live
  have last := (res g).mp j
  obtain ⟨h₁,first,more⟩ := seq_normal.mp ((out.mem g).mpr (sub j))
  obtain ⟨h₂,second,run⟩ := seq_normal.mp more
  rw [record,hsep_assoc] at m
  have oldq : h.get q = some .unit := load_cell m
  rw [hsep_swap] at m
  have oldd : h.get d = some (.int 0) := load_cell m
  rw [← hsep_assoc,hsep_comm] at m
  obtain ⟨u,f,_,whole,data,_⟩ := m
  have atStart (z) (i : z ∈ r :: xs.map Prod.fst) :
      ∃ v : Int, h.get z = some (.int v) := by
    obtain ⟨v,t⟩ := amount_at (xs := (r,k)::xs) data z i
    rw [whole]
    exact ⟨v,Heap.join_owned t⟩
  have ledger : h.get r = some (.int k) := by
    rw [whole]
    exact Heap.join_owned (load_cell data)
  obtain ⟨x,fresh,flag,pointer,save⟩ := copied oldq first
  simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
  have xq : x ≠ q := by rintro rfl; cases oldq.symm.trans fresh
  have xd : x ≠ d := by rintro rfl; cases oldd.symm.trans fresh
  have diff (z) (i : z ∈ r :: xs.map Prod.fst) : z ≠ q ∧ z ≠ d := by
    rcases List.mem_cons.mp i with rfl|b
    · exact ⟨(Ne.symm distinct.1.2.1),(Ne.symm distinct.2.1.1)⟩
    · exact ⟨by rintro rfl; exact distinct.1.2.2 b,by rintro rfl; exact distinct.2.1.2 b⟩
  obtain ⟨y,fresh',counter,_,keep⟩ := copied (save d _ (Ne.symm distinct.1.1) oldd) second
  have yq : y ≠ q := by rintro rfl; cases pointer.symm.trans fresh'
  have yd : y ≠ d := by
    rintro rfl; cases (save _ _ (Ne.symm distinct.1.1) oldd).symm.trans fresh'
  have xy : x ≠ y := by rintro rfl; cases flag.symm.trans fresh'
  have noX : x ∉ r :: xs.map Prod.fst := by
    intro i; obtain ⟨_,e⟩ := atStart x i; cases e.symm.trans fresh
  have noY : y ∉ r :: xs.map Prod.fst := by
    intro i
    obtain ⟨_,e⟩ := atStart y i
    cases (save _ _ (diff y i).1 e).symm.trans fresh'
  have unique : (x :: y :: r :: xs.map Prod.fst).Nodup := by
    exact List.nodup_cons.mpr ⟨by simp only [List.mem_cons,not_or] at noX ⊢; exact ⟨xy,noX⟩,
      List.nodup_cons.mpr ⟨noY,List.nodup_cons.mpr distinct.2.2⟩⟩
  suffices (x :: y :: r :: xs.map Prod.fst).length ≤ n by simpa using this
  apply src.payload_bound (h := h₂) (ι := ι) _ unique
  intro z mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|e|bill
  · refine ⟨_,keep _ _ xd flag,by simp,_,_,run,?_⟩
    simp [outside last _ xq xd (by rintro rfl; exact noX (by simp))]
  · refine ⟨_,counter,by simp,_,_,run,?_⟩
    simp [outside last _ yq yd (by rintro rfl; exact noY (by simp))]
  · subst z
    obtain ⟨a,b⟩ := diff r (by simp)
    refine ⟨_,keep _ _ b (save _ _ a ledger),by simp,_,_,run,?_⟩
    rw [hsep_comm] at last
    have z : g.get r = some (.int k') := load_cell last
    simp [z,change]
  · obtain ⟨a,b⟩ := diff z (.tail _ bill)
    obtain ⟨_,v⟩ := atStart z (.tail _ bill)
    refine ⟨_,keep _ _ b (save _ _ a v),by simp,_,_,run,?_⟩
    simp [outside last _ a b (by rintro rfl; exact distinct.2.2.1 bill)]


/-- The concrete batch really has the prescribed opening, followed by
a source command using exactly the same declared interface. -/
theorem batch_opening (start T L : Nat) (q d r a : Fin n) (items : List (Fin n)) :
    ∃ c, Source c ∧ ∀ ι : Fin n → Loc,
      batch (managed start T L) (ι q) (ι d) (ι r) ((a::items).map ι) =
        [cmd| *#(Value.loc (ι q)) := alloc(*#(Value.loc (ι q))) ;;
          *#(Value.loc (ι d)) := alloc(*#(Value.loc (ι d))) ;; {c ι}] := by
  let first := fun ι : Fin n → Loc =>
    through start T L (wire (ι q) (ι d) (ι a) (ι r)) ;;
      [cmd| *#(Value.loc (ι d)) := 0 ;; *#(Value.loc (ι q)) := #()]
  have made : Source first := by
    unfold first through
    simp only [wire,show (1 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide,show (3 : Fin 4) ≠ 2 by decide,↓reduceIte]
    cmd_source
  refine ⟨_,made.seq (batch_source (managed_source start T L) q d r items),?_⟩
  intro ι
  change ((_ ;; (_ ;; first ι)) ;; _) = _
  rw [seq_assoc,seq_assoc]
  rfl

/-- A paid sublist with nonzero sum supplies the changing exit
required above. The empty list and all-zero lists are not used to
justify the extra ledger port. -/
theorem batch_hit {start T L : Nat} (lt : start < L) (le : L ≤ T) (k : Int)
    (distinct : (q :: d :: r :: xs.map Prod.fst).Nodup) {paid : List Int}
    (part : paid.Sublist (xs.map Prod.snd)) :
    let slots := record (.loc q) (.loc d) 0 .unit
    Triple (Upper (Atom (hsep slots (hsep (pt (.loc r) (.int k)) (bills xs)))))
      (batch (managed start T L) q d r (xs.map Prod.fst))
      (Lower (Atom (hsep slots (pt (.loc r) (.int (k+paid.sum)))))) := by
  intro slots
  have diff : [q,d,r].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
    simp [distinct.1.1,distinct.1.2.1,distinct.2.1.1]
  have live := (batch_live_iff q d r [] (k+paid.sum)).mpr diff
  rw [bills,hsep_emp] at live
  apply (batch_spec lt le q d r xs k).weaken
  intro s m
  refine ⟨⟨_,live⟩,?_,fun _ => Iff.rfl⟩
  rintro h ⟨x,f,e,rfl,u,w⟩
  exact (m _).mpr ⟨x,f,e,rfl,u,paid,part,w⟩

end
end CSL.Cmd.Poll
