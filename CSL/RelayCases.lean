import CSL.Relay
import CSL.GateCases
import CSL.QueueCases

/-! Two lanes with a real heap boundary. The enabled lane carries a
ledger and one of two payloads; the waiting lane lacks both. -/
namespace CSL.Relay
noncomputable section
open Receipt Gate Queue

def flagAddr := loc 0
def ledger := loc 1
def marker (b : Bool) : Heap Word := Heap.cell (loc 2) (entry 8 b)
def markers : Group (Heap Word) := ⟨fun f => ∃ b, f = marker b,_,false,rfl⟩
def initialLedger := entry 9 false

def lanes (n m : Nat) : Routes Bool where
  enabled := id
  dest b := if b then n else m
  old _ := initialLedger
  payload _ := markers
  live := ⟨true,rfl⟩

def closed (m : Nat) : Row Word := (request m,Heap.cell flagAddr (bit false))
def positives (n : Nat) : Cap Word :=
  tensor (Group.one (received flagAddr ledger n initialLedger)) markers
def messages (n m : Nat) : Cap Word := (positives n).union (Group.one (closed m))

theorem loc_ne {n m} (h : n ≠ m) : loc n ≠ loc m :=
  fun e => h (congrArg (fun p : Addr => p.val.number) e)
theorem separated : flagAddr ≠ ledger := loc_ne (by decide)

theorem inhabited (n m : Nat) :
    inputs (lanes n m) flagAddr ledger (messages n m) := by
  refine ⟨(fun b => cond b (positives n) (Group.one (closed m))),?_,?_⟩
  · apply Group.ext; intro x; constructor
    · rintro (h|h)
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    · rintro ⟨i,h⟩; cases i
      · exact .inr h
      · exact .inl h
  · intro i; cases i
    · change Upper (Atom (fun v h => v = request m ∧ flagged flagAddr false h))
        (Group.one (closed m))
      apply upper_atom.mpr; rintro _ rfl; exact ⟨rfl,Heap.get_cell ..⟩
    · change Sep (AtRow (received flagAddr ledger n initialLedger)) (· = markers)
        (positives n)
      refine ⟨Group.one _,markers,?_,rfl,fun _ => Iff.rfl,rfl⟩
      rintro _ _ rfl ⟨b,rfl⟩
      apply Heap.disj.symm
      apply (Heap.disj_join ..).mpr
      exact ⟨cell_disjoint (loc_ne (by decide)) _ _,cell_disjoint (loc_ne (by decide)) _ _⟩

theorem lanes_iff (n m : Nat) : covered (lanes n m) ↔ n = m := by
  constructor
  · intro h; obtain ⟨⟨i,u⟩,e⟩ := h false
    change i = true at u; subst i; exact e
  · rintro rfl i
    exact ⟨⟨true,rfl⟩,by cases i <;> rfl⟩

theorem live_destinations (n m : Nat) :
    Triple (inputs (lanes n m) flagAddr ledger)
      (relay (spin flagAddr) congested buffered flagAddr ledger) (serves (lanes n m))
      ↔ n = m :=
  (client_iff separated (spin_ok flagAddr) congested_ok buffered_ok (lanes n m)
    ⟨_,inhabited n m⟩).trans (lanes_iff n m)

/-- The complete result relation, for either gate, any planner and any
submission service. A disabled route contributes neither a fault nor a key. -/
theorem outputs {f k s : Comp Word} (gate : Filter flagAddr f)
    (plan : Planner k) (service : Service s) (n m : Nat) :
    Triple (inputs (lanes n m) flagAddr ledger) (relay f k s flagAddr ledger)
      (Atom (fun v h => ∃ b d, (v,h) = attach (after ledger n b) (marker d))) := by
  apply (client separated gate plan service (lanes n m)).weaken
  intro r h z
  rw [h z]
  change (∃ i : Active (lanes n m), ∃ b t, markers.has t ∧
      z = attach (after ledger ((lanes n m).dest i.val) b) t) ↔
    ∃ b d, z = attach (after ledger n b) (marker d)
  constructor
  · rintro ⟨⟨i,e⟩,b,t,⟨d,rfl⟩,rfl⟩
    change i = true at e; subst i
    exact ⟨b,d,rfl⟩
  · rintro ⟨b,d,rfl⟩
    exact ⟨⟨true,rfl⟩,b,_,⟨d,rfl⟩,rfl⟩

theorem first_stack (n m : Nat) :
    Triple (inputs (lanes n m) flagAddr ledger) (relay (spin flagAddr) congested buffered flagAddr ledger)
      (Atom (fun v h => ∃ b d, (v,h) = attach (after ledger n b) (marker d))) :=
  outputs (spin_ok _) congested_ok buffered_ok n m

theorem replacement_stack (n m : Nat) :
    Triple (inputs (lanes n m) flagAddr ledger) (relay (check flagAddr) instant direct flagAddr ledger)
      (Atom (fun v h => ∃ b d, (v,h) = attach (after ledger n b) (marker d))) :=
  outputs (check_ok _) instant_ok direct_ok n m

theorem closed_empty (m : Nat) (a : Allocator Word) (z) :
    ¬ spin flagAddr (closed m) a z := by
  rw [spin_eval _ _ (show installed flagAddr (closed m).2 from ⟨false,Heap.get_cell ..⟩)]
  rintro ⟨e,_⟩
  simp [flagged,closed,bit,entry] at e

theorem wrong_split (m : Nat) (Q : Ctx Word) :
    ¬ Triple (AtRow (closed m)) (spin flagAddr) Q := by
  intro t
  obtain ⟨y,e⟩ := t.progress (x := closed m) Allocator.allFree (fun _ => Iff.rfl)
  exact closed_empty m _ _ e

/-- Moving the ledger read before the filter makes the actual two-lane
execution unsafe; no choice of postcondition can repair the contract. -/
theorem premature_read (n m : Nat) (tail : Comp Word) (Q : Ctx Word) :
    ¬ Triple (inputs (lanes n m) flagAddr ledger) (read ledger.val ;; tail) Q := by
  intro t
  obtain ⟨_,h,_⟩ := t.run (spread_sees _) (inhabited n m)
  have bad : read ledger.val (closed m) Allocator.allFree none := by
    have u : (Heap.cell flagAddr (bit false)).get ledger = none :=
      Heap.get_other _ _ separated.symm
    simp [read,access_missing u,closed]
  have hz : spread (messages n m) Allocator.allFree (some (closed m)) :=
    ⟨_,.inr rfl,rfl⟩
  exact step_safe h hz (seq_fault.mpr (.inl bad))

end
end CSL.Relay
