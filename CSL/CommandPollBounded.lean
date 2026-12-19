import CSL.CommandPollClient

/-! Stop retrying at a fixed horizon T, even if the pending reply
has never been overwritten. The cutoff used by the caller may differ. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {round : Cmd Loc}
  (q d : Value Loc) (T : Nat)

def bounded (q d : Value Loc) (T : Nat) (round : Cmd Loc) : Cmd Loc := [cmd|
  while: (if: *d < #(Value.int T) then (*q == #()) else #false)
    do {round}]

theorem bounded_source {n : Nat} {f : (Fin n → Loc) → Cmd Loc} (src : Source f)
    (i j : Fin n) : Source (fun ι => bounded (.loc (ι i)) (.loc (ι j)) T (f ι)) := by
  unfold bounded
  cmd_source

/-- No answer is required at a particular round. The counter step
ensures the timeout is a real contribution. The round command has
no obligation at or beyond T. -/
theorem bounded_spec (A : Nat → Bool → Prop)
    (response : ∀ i, i < T → Triple (Atom (record q d i .unit)) round
      (Atom (fun h => (∃ b, A i b ∧ record q d i (.bool b) h) ∨ record q d (i+1) .unit h))) :
    Triple (Atom (record q d 0 .unit)) (bounded q d T round)
      (Atom (fun h => replies q d (fun i b => i < T ∧ A i b) h ∨ record q d T .unit h)) := by
  let test := [operand| if: *d < #(Value.int T) then (*q == #()) else #false]
  let P (i) := Atom (record q d i .unit)
  let Q (i) := Atom (fun h => ∃ b, A i b ∧ record q d i (.bool b) h)
  have go (i) (lt : i < T) : P i ⊢ᶜ Upper (Atom (fun h => test h = some (.bool true))) := by
    intro u m
    apply upper_atom.mpr
    intro h t
    have v := (m h).mp t
    have slot := load_cell v
    rw [record,hsep_comm] at v
    simp [test,select,equal,less,val,load_cell v,slot,lt]
  have done (i) (lt : i < T) : Q i ⊢ᶜ Upper (Atom (fun h => test h = some (.bool false))) := by
    intro u m
    apply upper_atom.mpr
    intro h t
    obtain ⟨b,_,v⟩ := (m h).mp t
    have slot := load_cell v
    rw [record,hsep_comm] at v
    simp [test,select,equal,less,val,load_cell v,slot,lt]
  have stop : P T ⊢ᶜ Upper (Atom (fun h => test h = some (.bool false))) := by
    intro u m
    apply upper_atom.mpr
    intro h t
    have v := (m h).mp t
    rw [record,hsep_comm] at v
    simp [test,select,less,val,load_cell v]
  have next (i) (b) {h} (m : record q d i (.bool b) h) :
      ∃ g, record q d (i+1) .unit g := by
    obtain ⟨_,_,sep,rfl,⟨p,rfl,rfl⟩,⟨t,rfl,rfl⟩⟩ := m
    have ne : p ≠ t := by rintro rfl; simpa using sep p
    exact ⟨_,cell_intro (h := Heap.cell t (.int (i+1))) (Heap.get_other _ _ ne) (by simp)⟩
  suffices ∀ n i : Nat, i + n = T → Triple (P i) (loop test round)
      (Atom (fun h => replies q d (fun j b => i ≤ j ∧ j < T ∧ A j b) h ∨ record q d T .unit h)) by
    simpa only [P,test,bounded,Nat.zero_le,true_and] using this T 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro i e
    have iT : i = T := by omega
    subst i
    apply (loop_done stop round).weaken
    intro s m h
    refine ⟨fun t => .inr ((m h).mp t),?_⟩
    rintro (⟨j,b,⟨l,r,_⟩,_⟩|t)
    · omega
    · exact (m h).mpr t
  | succ n ih =>
    intro i e
    have lt : i < T := by omega
    let Y (h : Heap Loc) := ∃ b, A i b ∧ record q d i (.bool b) h
    let R (m : Nat) (h : Heap Loc) :=
      replies q d (fun j b => m ≤ j ∧ j < T ∧ A j b) h ∨ record q d T .unit h
    have split : R i = fun h => Y h ∨ R (i+1) h := by
      funext h
      apply propext
      constructor
      · rintro (⟨j,b,⟨l,r,a⟩,t⟩|t)
        · by_cases v : i = j
          · subst j
            exact .inl ⟨b,a,t⟩
          · exact .inr (.inl ⟨j,b,⟨by omega,r,a⟩,t⟩)
        · exact .inr (.inr t)
      · rintro (⟨b,a,t⟩|(⟨j,b,⟨l,r,a⟩,t⟩|t))
        · exact .inl ⟨i,b,⟨Nat.le_refl _,lt,a⟩,t⟩
        · exact .inl ⟨j,b,⟨by omega,r,a⟩,t⟩
        · exact .inr t
    apply loop_more (go i lt) (response i lt)
    change Triple _ (loop test round) (Atom (R i))
    rw [split]
    have step := ih (i+1) (by omega)
    by_cases live : ∃ h, Y h
    · obtain ⟨h,b,_,m⟩ := id live
      have other := next i b m
      apply ((loop_done (done i lt) round).plus step).consequence
      · intro s r
        exact plus_iff.mpr ⟨⟨_,live⟩,⟨_,other⟩,Group.ext r,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
      · intro s r
        obtain ⟨u,w,rfl,y,z⟩ := plus_iff.mp r
        exact fun h => or_congr (y h) (z h)
    · have none (h) : ¬ Y h := fun m => live ⟨h,m⟩
      change Triple (Atom (fun h => Y h ∨ record q d (i+1) .unit h)) _ _
      simp only [none,false_or]
      exact step

/-- The timeout itself supplies a negative decision. For a positive
one, some time strictly before the cutoff must allow approval. -/
theorem bounded_iff {p t : Loc} (ne : p ≠ t) (L : Nat) (A : Nat → Bool → Prop)
    (response : ∀ i, i < T → Triple (Atom (record (.loc p) (.loc t) i .unit)) round
      (Atom (fun h => (∃ b, A i b ∧ record (.loc p) (.loc t) i (.bool b) h) ∨
        record (.loc p) (.loc t) (i+1) .unit h))) :
    let q := Value.loc p
    let d := Value.loc t
    Triple (Atom (record q d 0 .unit)) (bounded q d T round)
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) ↔
    L ≤ T ∧ ∃ i, i < L ∧ A i true := by
  intro q d
  have can (i) (x) : ∃ h, record q d i x h :=
    ⟨_,cell_intro (h := Heap.cell t (.int i)) (Heap.get_other _ _ ne) (by simp [d])⟩
  have full := bounded_spec q d T A response
  constructor
  · intro z
    obtain ⟨s,_,u,v⟩ := (full.both z).run
      (spread_sees ⟨_,can 0 .unit⟩) (fun _ => Iff.rfl)
    obtain ⟨cover,hit,_⟩ := plus_upper_iff.mp v
    constructor
    · obtain ⟨h,m⟩ := can T .unit
      have i := (u h).mpr (.inr m)
      have e := upper_atom.mp cover i
      apply Nat.le_of_not_lt
      intro lt
      rcases e with e|e <;> have j := (selected_record q d L m).mp e <;> simp [lt] at j
    · obtain ⟨h,m,t⟩ := lower_upper_atom.mp hit
      rcases (u h).mp m with ⟨i,b,⟨_,a⟩,g⟩|g
      · have eq := (selected_record q d L g).mp t
        by_cases lt : i < L
        · simp [lt] at eq
          exact ⟨i,lt,eq ▸ a⟩
        · simp [lt] at eq
      · have eq := (selected_record q d L g).mp t
        split at eq <;> cases eq
  · rintro ⟨le,i,lt,ok⟩
    have timeout {h} (m : record q d T .unit h) : selected q d L false h :=
      (selected_cells _ _ _ _ _).mpr ⟨T,.unit,m,by simp [Nat.not_lt.mpr le]⟩
    apply full.weaken
    intro s m
    obtain ⟨h,x⟩ := can i (.bool true)
    obtain ⟨g,y⟩ := can T .unit
    apply plus_upper_iff.mpr
    refine ⟨upper_atom.mpr ?_,lower_upper_atom.mpr ⟨h,(m h).mpr
      (.inl ⟨i,true,⟨by omega,ok⟩,x⟩),due_selected q d L true h ⟨i,true,by simp [lt],x⟩⟩,
      lower_upper_atom.mpr ⟨g,(m g).mpr (.inr y),timeout y⟩⟩
    intro f n
    rcases (m f).mp n with ⟨j,b,_,z⟩|z
    · cases e : if j < L then b else false with
      | false => exact .inr (due_selected q d L false f ⟨j,b,e,z⟩)
      | true => exact .inl (due_selected q d L true f ⟨j,b,e,z⟩)
    · exact .inr (timeout z)


/-- A service that is not open yet can only advance the counter.
Once open, it can approve or keep waiting. -/
def attempt (q d : Value Loc) (start : Nat) : Cmd Loc := [cmd|
  if: *d < #(Value.int start) then (*d := *d + 1)
  else choose((*q := #true),(*d := *d + 1))]

theorem attempt_source (start : Nat) :
    Source (fun ι : Fin 2 → Loc => bounded (.loc (ι 0)) (.loc (ι 1)) T
      (attempt (.loc (ι 0)) (.loc (ι 1)) start)) := by
  unfold bounded attempt
  cmd_source

theorem attempt_spec (start i : Nat) :
    Triple (Atom (record q d i .unit)) (attempt q d start)
      (Atom (fun h => (∃ b, (start ≤ i ∧ b = true) ∧ record q d i (.bool b) h) ∨
        record q d (i+1) .unit h)) := by
  have retry : Triple (Atom (record q d i .unit)) [cmd| *d := *d + 1]
      (Atom (record q d (i+1) .unit)) := by
    simp only [record,hsep_comm (pt q _) (pt d _)]
    apply assign
    intro h m
    simp [arith,val,load_cell m]
  have test : Atom (record q d i .unit) ⊢ᶜ Upper (Atom (fun h =>
      [operand| *d < #(Value.int start)] h = some (.bool (decide (i < start))))) := by
    intro s m
    apply upper_atom.mpr
    intro h t
    have u := (m h).mp t
    rw [record,hsep_comm] at u
    simp [less,val,load_cell u]
  by_cases early : i < start
  · simp only [early,decide_true] at test
    apply branch_yes test
    simpa [Nat.not_le.mpr early] using retry
  · simp only [early,decide_false] at test
    apply branch_no test
    have ok := assign (pt d (.int i)) q .unit (.bool true) (e := val (.bool true))
      (fun _ _ => rfl)
    apply (ok.either retry).weaken
    intro s m
    obtain ⟨x,y,rfl,a,b⟩ := plus_iff.mp m
    intro h
    simp only [Nat.le_of_not_lt early,true_and,exists_eq_left]
    exact or_congr (a h) (b h)

theorem attempt_iff {p t : Loc} (ne : p ≠ t) (start L : Nat) :
    let q := Value.loc p
    let d := Value.loc t
    Triple (Atom (record q d 0 .unit)) (bounded q d T (attempt q d start))
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) ↔
    start < L ∧ L ≤ T := by
  intro q d
  refine Iff.trans (bounded_iff T ne L (fun i b => start ≤ i ∧ b = true)
    (fun i _ => attempt_spec _ _ start i)) ?_
  constructor
  · rintro ⟨le,i,before,after,_⟩
    exact ⟨by omega,le⟩
  · rintro ⟨lt,le⟩
    exact ⟨le,start,lt,Nat.le_refl _,rfl⟩

end
end CSL.Cmd.Poll
