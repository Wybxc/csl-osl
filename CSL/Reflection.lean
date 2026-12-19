import CSL.Lift
import CSL.Opacity
import CSL.Coverage

/-! Reflection of upper bounds through one externally owned cell.
An individual bad exit can be transported to that cell when the input
and result test respect renaming. This establishes a safety bound. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {c : Comp Loc} {x : Row Loc}
  {φ : Value Loc → HProp Loc}

/-- Under the maximal policy check the entire Outcome, including faults. -/
theorem Prog.bound_at (t : Prog c) :
    BoundedBy (AtRow x) c φ ↔
      ∀ z, c x .allFree z → ∃ y, z = some y ∧ row φ y := by
  constructor
  · exact fun h => h (r := Group.one x) (fun _ => Iff.rfl) rfl _
  · intro h r p y hy a z hz
    have e : y = x := (p y).mp hy
    subst y; exact h z (t.allFree hz)

namespace HeapLang
variable {i : Value Loc}

theorem Renaming.cell (s : Renaming Loc) (p : Loc) (w : Value Loc) :
    s.heap (Heap.cell p w) = Heap.cell (s.loc p) (s.act w) := by
  rw [Heap.cell,s.put,s.emp]; rfl

theorem Renaming.join (s : Renaming Loc) (h f : Heap Loc) :
    s.heap (h.join f) = (s.heap h).join (s.heap f) := by
  apply Heap.ext; intro p
  change ((h.get (s.loc p)).or (f.get (s.loc p))).map s.act =
    ((h.get (s.loc p)).map s.act).or ((f.get (s.loc p)).map s.act)
  cases h.get (s.loc p) <;> rfl

/-- Swap the chosen spare location with a prescribed one. Only this
step needs opacity. The unframed output may be renamed, including any
stored or dangling locations in nested values. -/
theorem lift_at_cell (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (p : Loc) (w : Value Loc) {a z} (run : fromInput k (i,Heap.emp) a z) :
    ∃ s : Renaming Loc,
      fromInput k (i,Heap.cell p w) .allFree
        (z.map (fun y => attach (s.onRow y) (Heap.cell p w))) ∧
      ∀ y, z = some y → (s.heap y.2).get p = none := by
  obtain ⟨q,_,clear,lift⟩ := (fromInput_prog k).lift_cell run
  let s := swap q p
  have e : s.loc q = p := swap_left _ _
  have h := (fromInput_rename k s _ _ _).mp (lift (s.act w))
  have h := (fromInput_prog k).allFree h
  refine ⟨s,?_,?_⟩
  · cases z <;> simpa only [attach,Heap.emp_join,Renaming.onRow,Option.map_some,
      Option.map_none,Renaming.join,Renaming.cell,Renaming.twice,e,fixed] using h
  · intro y m
    rw [← e,s.get,clear y m]; rfl

/-- One fixed frame tests the unframed bound in both directions.
The input is invariant under renaming and the value test is invariant
under the same renamings. The framed post may check the old cell
exactly or allow any value there, provided the old value is allowed. -/
theorem bound_cell_iff (k : Var → Expr Loc) (fixed : ∀ s : Renaming Loc, s.act i = i)
    (p : Loc) (w : Value Loc) {ok : Value Loc → Prop}
    (back : ∀ (s : Renaming Loc) v, ok (s.act v) → ok v)
    (allowed : Value Loc → Prop) (accept : allowed w) :
    BoundedBy (AtRow (i,Heap.emp)) (fromInput k) (fun v h => ok v ∧ emp h) ↔
    BoundedBy (AtRow (i,Heap.cell p w)) (fromInput k)
      (fun v h => ok v ∧ ∃ w', allowed w' ∧ pt (.loc p) w' h) := by
  have prog := fromInput_prog k
  rw [prog.bound_at,prog.bound_at]
  constructor
  · intro small z h
    have safe : ¬ fromInput k (i,Heap.emp) ((Allocator.allFree).down (Heap.cell p w)) none := by
      intro bad
      obtain ⟨_,e,_⟩ := small none (prog.allFree bad)
      contradiction
    have g := prog.simulates .allFree (i,Heap.emp) (Heap.cell p w) (Heap.emp_disj _) safe
    obtain ⟨y,k,e⟩ := g.2 (z := z) (by simpa [attach] using h)
    obtain ⟨u,h',b,m⟩ := small _ (prog.allFree k)
    cases Option.some.inj h'
    change y.2 = Heap.emp at m
    exact ⟨_,e,b,w,accept,p,rfl,by simp [attach,m]⟩
  · intro large z h
    obtain ⟨s,run,clear⟩ := lift_at_cell k fixed p w h
    obtain ⟨y,e,b,w',_,m⟩ := large _ run
    cases z with
    | none => contradiction
    | some x =>
      cases Option.some.inj e
      rw [pt_loc] at m
      change (s.heap x.2).join (Heap.cell p w) = Heap.cell p w' at m
      have empty : s.heap x.2 = Heap.emp := by
        apply Heap.ext; intro q
        by_cases a : q = p
        · subst q; exact clear x rfl
        have eq := congrArg (fun t : Heap Loc => t.get q) m
        change ((s.heap x.2).get q).or ((Heap.cell p w).get q) = (Heap.cell p w').get q at eq
        simp only [Heap.cell,Heap.get_other _ _ a,Heap.get_emp] at eq
        cases g : (s.heap x.2).get q <;> simp [g] at eq ⊢
      exact ⟨x,rfl,back s x.1 b,by change x.2 = Heap.emp; rw [← s.heap_heap x.2,empty,s.emp]⟩

end HeapLang
end
end CSL
