import CSL.Relay
import CSL.GateCases
import CSL.QueueCases

/-! Two lanes with a real heap boundary. The enabled lane carries a
ledger and one of two payloads; the waiting lane lacks both. -/
namespace CSL.Relay
noncomputable section
open Receipt Gate Queue

variable {Loc : Type} [InfiniteLoc Loc] {flagAddr ledger payloadCell : Loc}

def marker (p : Loc) (b : Bool) : Heap Loc := Heap.cell p (entry 8 b)
def markers (p : Loc) : Group (Heap Loc) := ⟨fun f => ∃ b, f = marker p b,_,false,rfl⟩
def initialLedger : Value Loc := entry 9 false

def lanes (payloadCell : Loc) (n m : Nat) : Routes Loc Bool where
  enabled := id
  dest b := if b then n else m
  old _ := initialLedger
  payload _ := markers payloadCell
  live := ⟨true,rfl⟩

def closed (flagAddr : Loc) (m : Nat) : Row Loc :=
  (request m,Heap.cell flagAddr (.bool false))
def positives (flagAddr ledger payloadCell : Loc) (n : Nat) : Cap Loc :=
  tensor (Group.one (received flagAddr ledger n initialLedger)) (markers payloadCell)
def messages (flagAddr ledger payloadCell : Loc) (n m : Nat) : Cap Loc :=
  (positives flagAddr ledger payloadCell n).union (Group.one (closed flagAddr m))

theorem inhabited (hp : payloadCell ≠ flagAddr) (hj : payloadCell ≠ ledger) (n m : Nat) :
    inputs (lanes payloadCell n m) flagAddr ledger (messages flagAddr ledger payloadCell n m) := by
  refine ⟨(fun b => cond b (positives flagAddr ledger payloadCell n) (Group.one (closed flagAddr m))),?_,?_⟩
  · apply Group.ext; intro x; constructor
    · rintro (h|h)
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    · rintro ⟨i,h⟩; cases i
      · exact .inr h
      · exact .inl h
  · intro i; cases i
    · change Upper (Atom (fun v h => v = request m ∧ flagged flagAddr false h))
        (Group.one (closed flagAddr m))
      apply upper_atom.mpr; rintro _ rfl; exact ⟨rfl,Heap.get_cell ..⟩
    · change Sep (AtRow (received flagAddr ledger n initialLedger)) (· = markers payloadCell)
        (positives flagAddr ledger payloadCell n)
      refine ⟨Group.one _,markers payloadCell,?_,rfl,fun _ => Iff.rfl,rfl⟩
      rintro _ _ rfl ⟨b,rfl⟩
      apply Heap.disj.symm
      apply (Heap.disj_join ..).mpr
      exact ⟨cell_disjoint hp _ _,cell_disjoint hj _ _⟩

theorem lanes_iff (n m : Nat) : covered (lanes payloadCell n m) ↔ n = m := by
  constructor
  · intro h; obtain ⟨⟨i,u⟩,e⟩ := h false
    change i = true at u; subst i; exact e
  · rintro rfl i
    exact ⟨⟨true,rfl⟩,by cases i <;> rfl⟩

theorem live_destinations (separated : flagAddr ≠ ledger)
    (hp : payloadCell ≠ flagAddr) (hj : payloadCell ≠ ledger) (n m : Nat) :
    Triple (inputs (lanes payloadCell n m) flagAddr ledger)
      (relay (spin flagAddr) congested buffered flagAddr ledger) (serves (lanes payloadCell n m))
      ↔ n = m :=
  (client_iff separated (spin_ok flagAddr) congested_ok buffered_ok (lanes payloadCell n m)
    ⟨_,inhabited hp hj n m⟩).trans (lanes_iff n m)

/-- The complete result relation, for either gate, any planner and any
submission service. A disabled route contributes neither a fault nor a key. -/
theorem outputs (separated : flagAddr ≠ ledger) {f k s : Comp Loc} (gate : Filter flagAddr f)
    (plan : Planner k) (service : Service s) (n m : Nat) :
    Triple (inputs (lanes payloadCell n m) flagAddr ledger) (relay f k s flagAddr ledger)
      (Atom (fun v h => ∃ b d, (v,h) = attach (after ledger n b) (marker payloadCell d))) := by
  apply (client separated gate plan service (lanes payloadCell n m)).weaken
  intro r h z
  rw [h z]
  change (∃ i : Active (lanes payloadCell n m), ∃ b t, (markers payloadCell).has t ∧
      z = attach (after ledger ((lanes payloadCell n m).dest i.val) b) t) ↔
    ∃ b d, z = attach (after ledger n b) (marker payloadCell d)
  constructor
  · rintro ⟨⟨i,e⟩,b,t,⟨d,rfl⟩,rfl⟩
    change i = true at e; subst i
    exact ⟨b,d,rfl⟩
  · rintro ⟨b,d,rfl⟩
    exact ⟨⟨true,rfl⟩,b,_,⟨d,rfl⟩,rfl⟩

theorem first_stack (separated : flagAddr ≠ ledger) (n m : Nat) :
    Triple (inputs (lanes payloadCell n m) flagAddr ledger) (relay (spin flagAddr) congested buffered flagAddr ledger)
      (Atom (fun v h => ∃ b d, (v,h) = attach (after ledger n b) (marker payloadCell d))) :=
  outputs separated (spin_ok _) congested_ok buffered_ok n m

theorem replacement_stack (separated : flagAddr ≠ ledger) (n m : Nat) :
    Triple (inputs (lanes payloadCell n m) flagAddr ledger) (relay (check flagAddr) instant direct flagAddr ledger)
      (Atom (fun v h => ∃ b d, (v,h) = attach (after ledger n b) (marker payloadCell d))) :=
  outputs separated (check_ok _) instant_ok direct_ok n m

theorem closed_empty (m : Nat) (a : Allocator Loc) (z) :
    ¬ spin flagAddr (closed flagAddr m) a z := by
  rw [spin_eval _ _ (show installed flagAddr (closed flagAddr m).2 from ⟨false,Heap.get_cell ..⟩)]
  rintro ⟨e,_⟩
  simp [flagged,closed] at e

theorem wrong_split (m : Nat) (Q : Ctx Loc) :
    ¬ Triple (AtRow (closed flagAddr m)) (spin flagAddr) Q := by
  intro t
  obtain ⟨y,e⟩ := t.progress (x := closed flagAddr m) Allocator.allFree (fun _ => Iff.rfl)
  exact closed_empty m _ _ e

/-- Moving the ledger read before the filter makes the actual two-lane
execution unsafe; no choice of postcondition can repair the contract. -/
theorem premature_read (separated : flagAddr ≠ ledger)
    (hp : payloadCell ≠ flagAddr) (hj : payloadCell ≠ ledger) (n m : Nat) (tail : Comp Loc) (Q : Ctx Loc) :
    ¬ Triple (inputs (lanes payloadCell n m) flagAddr ledger) (read (Value.loc ledger) ;; tail) Q := by
  intro t
  obtain ⟨_,h,_⟩ := t.run (spread_sees _) (inhabited hp hj n m)
  have bad : read (Value.loc ledger) (closed flagAddr m) Allocator.allFree none := by
    have u : (Heap.cell flagAddr (Value.bool false)).get ledger = none :=
      Heap.get_other _ _ separated.symm
    simp [read,access_missing u,closed]
  have hz : spread (Loc := Loc) (messages flagAddr ledger payloadCell n m) Allocator.allFree (some (closed flagAddr m)) :=
    ⟨_,.inr rfl,rfl⟩
  exact step_safe h hz (seq_fault.mpr (.inl bad))

end
end CSL.Relay
