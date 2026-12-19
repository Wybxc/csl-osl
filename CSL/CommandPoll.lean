import CSL.CommandRounds
import CSL.CommandSource
import CSL.CommandFootprint
import CSL.CommandRequirement

/-! A caller may receive a decision now or retry. Compare a service
with both answers at every delay and a service where approval only
arrives after the deadline. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {answer : Cmd Loc} (q d : Value Loc)

/-- Unit means waiting. A boolean is an actual decision. -/
def record (q d : Value Loc) (i : Nat) (x : Value Loc) : HProp Loc :=
  hsep (pt q x) (pt d (.int i))

def replies (q d : Value Loc) (A : Nat → Bool → Prop) : HProp Loc := fun h =>
  ∃ i b, A i b ∧ record q d i (.bool b) h

def poll (q d : Value Loc) (answer : Cmd Loc) : Cmd Loc :=
  [cmd| while: *q == #() do choose({answer},(*d := *d + 1))]

theorem poll_source {n : Nat} {f : (Fin n → Loc) → Cmd Loc} (src : Source f)
    (i j : Fin n) : Source (fun ι => poll (.loc (ι i)) (.loc (ι j)) (f ι)) := by
  unfold poll
  cmd_source

/-- The service specifies its permitted answers at each delay.
Each complete contribution is exact. The retry counter is a real
caller-owned cell. -/
theorem poll_spec (A : Nat → Bool → Prop)
    (response : ∀ i, Triple (Atom (record q d i .unit)) answer
      (Atom (fun h => ∃ b, A i b ∧ record q d i (.bool b) h))) :
    Triple (Atom (record q d 0 .unit)) (poll q d answer) (Atom (replies q d A)) := by
  let P (i) := Atom (record q d i .unit)
  let Q (i) := Atom (fun h => ∃ b, A i b ∧ record q d i (.bool b) h)
  have test (i) : P i ⊢ᶜ Upper (Atom (fun h => [operand| *q == #()] h = some (.bool true))) := by
    intro u m
    apply upper_atom.mpr
    intro h v
    simp [equal,load_cell ((m h).mp v),val]
  have done (i) : Q i ⊢ᶜ Upper (Atom (fun h => [operand| *q == #()] h = some (.bool false))) := by
    intro u m
    apply upper_atom.mpr
    intro h v
    obtain ⟨b,_,k⟩ := (m h).mp v
    simp [equal,load_cell k,val]
  have retry (i : Nat) : Triple (P i) [cmd| *d := *d + 1] (P (i+1)) := by
    simp only [P,record,hsep_comm (pt q _) (pt d _)]
    apply assign
    intro h m
    simp [arith,val,load_cell m]
  exact (loop_rounds P Q test done (fun i => (response i).either (retry i))).weaken
    (fun s m => ((sumOf_atom _ s).mp m).2)

/-- One implementation can return either decision at every delay. -/
theorem both_spec :
    Triple (Atom (record q d 0 .unit))
      (poll q d [cmd| choose((*q := #true),(*q := #false))])
      (Atom (replies q d (fun _ _ => True))) := by
  apply poll_spec
  intro i
  have set (b : Bool) := assign (pt d (.int i)) q .unit (.bool b)
    (e := val (.bool b)) (fun _ _ => rfl)
  apply ((set true).either (set false)).weaken
  intro s m
  obtain ⟨_,_,rfl,y,n⟩ := plus_iff.mp m
  intro h
  constructor
  · rintro (a|a)
    · exact ⟨true,trivial,(y h).mp a⟩
    · exact ⟨false,trivial,(n h).mp a⟩
  · rintro ⟨(_|_),_,a⟩
    · exact .inr ((n h).mpr a)
    · exact .inl ((y h).mpr a)

/-- The second one can approve only when the counter has reached L.
There is a refusal before L and an approval at L whenever L is positive. -/
theorem late_spec (L : Nat) :
    Triple (Atom (record q d 0 .unit))
      (poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true])
      (Atom (replies q d (fun i b => b = decide (L ≤ i)))) := by
  apply poll_spec
  intro i
  simp only [exists_eq_left,record]
  apply assign
  intro h m
  rw [hsep_comm] at m
  by_cases b : L ≤ i
  · simp [select,less,val,load_cell m,b,Nat.not_lt.mpr b]
  · simp [select,less,val,load_cell m,b,Nat.lt_of_not_ge b]

theorem both_source :
    Source (fun ι : Fin 2 → Loc =>
      let q := Value.loc (ι 0)
      poll q (.loc (ι 1)) [cmd| choose((*q := #true),(*q := #false))]) := by
  unfold poll
  cmd_source

theorem late_source (L : Nat) :
    Source (fun ι : Fin 2 → Loc =>
      let q := Value.loc (ι 0)
      let d := Value.loc (ι 1)
      poll q d [cmd| *q := if: *d < #(Value.int L) then #false else #true]) := by
  unfold poll
  cmd_source

end
end CSL.Cmd.Poll
