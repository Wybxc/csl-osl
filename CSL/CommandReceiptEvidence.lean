import CSL.CommandReceiptLog

/-! A nonempty slice of actual retries must include a success.
Merely not trying is no longer a witness. The guarded contract also
specifies memory ownership on every exit. -/
namespace CSL.Cmd.Settlement
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {q r t : Loc} {k : Int} {c : Cmd Loc} {P : HCtx Loc}

def retryEvidence (x z : Value Loc) : HCtx Loc :=
  let record := fun w => hsep (pt x w) (pt z .unit)
  let tried := fun h => ∃ v, record (.bool v) h
  Both (Upper (Atom (fun h => record .unit h ∨ tried h)))
    (Cond tried (Lower (Upper (Atom (record (.bool true))))))

theorem log_hit (qt : q ≠ t) (r : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z .unit)
        (Plus (Atom (decision x y k true)) (Atom (decision x y k false))))
      ((stamp x y ;; publish x z) ;; logRetry x y z) (retryEvidence x z) := by
  intro x y z
  rintro X ⟨s,obs,m⟩
  let code := (stamp x y ;; publish x z) ;; logRetry x y z
  let T := Heap.cell t (.unit : Value Loc)
  let base := (Heap.cell q .unit).join T
  let result := fun g => ∃ a h, X a (some h) ∧ code h a (some g)
  have witness (w : Value Loc) : hsep (pt x w) (pt z .unit) ((Heap.cell q w).join T) :=
    ⟨_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩
  have live : ∃ g, result g := by
    obtain ⟨h,i⟩ := s.live
    obtain ⟨a,j⟩ := origin obs i
    obtain ⟨_,d⟩ := framed_decision m i
    obtain ⟨b,o⟩ := a.ready base
    exact ⟨_,a,h,j,(log_retry_eval qt d a _).mpr ⟨b,o,b,o,rfl⟩⟩
  refine ⟨⟨result,live⟩,sees_extend obs ?_ (fun _ => Iff.rfl),upper_atom.mpr ?_,?_⟩
  · intro a h j bad
    obtain ⟨_,d⟩ := framed_decision m (seen obs j)
    obtain ⟨_,_,_,_,e⟩ := (log_retry_eval qt d a none).mp bad
    contradiction
  · rintro g ⟨a,h,j,run⟩
    obtain ⟨_,d⟩ := framed_decision m (seen obs j)
    obtain ⟨_,_,_,_,e⟩ := (log_retry_eval qt d a _).mp run
    cases Option.some.inj e
    split
    · exact .inr ⟨_,witness _⟩
    · exact .inl (witness _)
  · intro u slice
    obtain ⟨g,i⟩ := u.live
    obtain ⟨⟨a,h,j,run⟩,f,fired⟩ := (slice g).mp i
    obtain ⟨_,d⟩ := framed_decision m (seen obs j)
    obtain ⟨b,o,_,_,e⟩ := (log_retry_eval qt d a _).mp run
    have firedAt : b = r := by
      by_cases yes : b = r
      · exact yes
      have flag : g.get q = some (.bool f) := load_cell fired
      rw [Option.some.inj e,ite_eq_right yes,Heap.join_owned (Heap.get_cell ..)] at flag
      cases Option.some.inj flag
    subst b
    have good : result ((Heap.cell q (.bool true)).join T) :=
      ⟨a,h,j,(log_retry_eval qt d a _).mpr ⟨r,o,r,o,by simp [T]⟩⟩
    exact lower_upper_atom.mpr ⟨_,(slice _).mpr
      ⟨good,true,witness _⟩,witness _⟩

theorem log_repaired (qt : q ≠ t) (made : Program c)
    (check : Triple P c (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (fun f => ∃ w, pt z w f) P)
      (c ;; (store (val z) (val .unit) ;;
        ((stamp x y ;; publish x z) ;; logRetry x y z))) (retryEvidence x z) := by
  intro x y z
  exact (frame check made _).bind ((initialize_iff t .unit).mpr (log_hit qt r k))


theorem log_iff (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) (made : Program c)
    (check : Triple (reviews (.loc q) (.loc r) k) c
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) (w : Value Loc) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc t
    Triple (Resource (pt z w) (reviews x y k))
        ((c ;; (stamp x y ;; publish x z)) ;; logRetry x y z) (retryEvidence x z) ↔
      w = .unit := by
  intro x y z
  rw [seq_assoc c]
  constructor
  · intro success
    apply Classical.byContradiction
    intro diff
    obtain ⟨a,first,second⟩ := different_offers qr qt rt diff
    obtain ⟨s,p⟩ := review_group qr qt rt k w
    obtain ⟨_,out,m⟩ := (frame check made _).run (fixed_sees a s) p
    have ok := success _ ⟨s,fixed_sees a s,p⟩
    rw [extend_seq] at ok
    obtain ⟨u,obs,_,cond⟩ := ok
    have bad g (i : u.has g) : hsep (pt x (.bool false)) (pt z .unit) g := by
      obtain ⟨δ,h,j,run⟩ := (exit_iff obs g).mp i
      obtain ⟨_,stepD⟩ := framed_decision m (seen out j)
      obtain ⟨_,⟨rfl,_⟩,_⟩ := step.mp j
      obtain ⟨b,o,d,l,eq⟩ := (log_retry_eval qt stepD _ _).mp run
      have no : d ≠ r := by rintro rfl; exact second l
      rw [Option.some.inj eq,first b o,ite_eq_left rfl,decide_eq_false no]
      exact ⟨_,_,cell_disjoint qt _ _,rfl,by simp [x],by simp [z]⟩
    have hit := cond u (fun g => ⟨fun i => ⟨i,false,bad g i⟩,And.left⟩)
    obtain ⟨g,i,yes⟩ := lower_upper_atom.mp hit
    have f : g.get q = some (.bool false) := load_cell (bad g i)
    have b : g.get q = some (.bool true) := load_cell yes
    cases Option.some.inj (b.symm.trans f)
  · rintro rfl
    exact (frame check made _).bind (log_hit qt r k)

theorem logged_clients {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
    (src : Source lib) (wire : Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      (lib (ι ∘ wire) ;; (stamp x y ;; publish x z)) ;; logRetry x y z) ∧
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      lib (ι ∘ wire) ;; (store (val z) (val .unit) ;;
        ((stamp x y ;; publish x z) ;; logRetry x y z))) :=
  ⟨.seq (issue_client_source src wire).1 logRetry_source,
    .seq (src.reindex wire) (.seq (.store (.port 2) (.lit .unit))
      (.seq issue_source logRetry_source))⟩

end
end CSL.Cmd.Settlement
