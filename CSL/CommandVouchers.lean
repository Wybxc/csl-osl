import CSL.CommandFootprint
import CSL.CommandSource
import CSL.CommandControl

/-! A chain of indistinguishable vouchers. The head is a real caller
cell. Each voucher is one allocated cell containing a link. -/
namespace CSL
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc]

namespace Cmd.Vouchers

/-- The head remains allocated even for zero vouchers. Its final
link is unit. Every other link owns the cell it targets. -/
def stock (head : Value Loc) : Nat → HProp Loc
  | 0 => pt head .unit
  | n+1 => fun h => ∃ x, hsep (pt head x) (stock x n) h

variable (head p : Value Loc)

/-- One allocation supplies a fresh link. Its contents are the old
head pointer, even when that pointer is the end marker. -/
theorem push (n : Nat) :
    Triple (Upper (Atom (stock head n))) [cmd| *head := alloc(*head)]
      (Upper (Atom (stock head (n+1)))) := by
  have add (v : Value Loc) (F : HProp Loc) :=
    allocate head v v F (e := load (val head)) (fun _ m => load_cell m)
  cases n with
  | zero => simpa only [stock,hsep_emp] using add .unit emp
  | succ n =>
    simp only [stock]
    apply upper_exists
    intro v
    refine (add v (stock v n)).weaken ?_
    intro r u
    apply upper_atom.mpr
    intro h a
    obtain ⟨x,g,f,d,rfl,m,t⟩ := upper_atom.mp u a
    exact ⟨x,g,f,d,rfl,m,v,t⟩

/-- Save the old node before advancing the head. Free exactly that
node, then release the working slot for the payment service. -/
def pop (head p : Value Loc) : Cmd Loc := [cmd|
  *p := *head ;;
  *head := **head ;;
  free(*p) ;;
  *p := #()]

theorem pop_source :
    Source (fun ι : Fin 2 → Loc => pop (.loc (ι 0)) (.loc (ι 1))) := by
  unfold pop
  cmd_source

private theorem pop_cell (x y : Value Loc) (F : HProp Loc) :
    Triple (Upper (Atom (hsep (pt p .unit) (hsep (pt head x) (hsep (pt x y) F)))))
      (pop head p) (Upper (Atom (hsep (pt p .unit) (hsep (pt head y) F)))) := by
  unfold pop
  refine (assign_upper p .unit x _ ?_).bind ?_
  · intro h m
    rw [hsep_swap] at m
    exact ⟨rfl,load_cell m⟩
  rw [hsep_swap]
  refine (assign_upper head x y _ ?_).bind ?_
  · intro h m
    have first := load_cell m
    rw [hsep_swap (pt p _),hsep_swap (pt head _)] at m
    exact ⟨rfl,by rw [load,first]; exact load_cell m⟩
  rw [hsep_swap (pt p _),hsep_swap (pt head _),hsep_swap (pt head _) (pt p _)]
  refine (free_at x y _ ?_).bind (assign_upper p x .unit _ (fun _ _ => ⟨rfl,rfl⟩))
  intro h m
  rw [hsep_swap] at m
  exact load_cell m

theorem pop_spec (n : Nat) :
    Triple (Upper (Atom (hsep (pt p .unit) (stock head (n+1)))))
      (pop head p) (Upper (Atom (hsep (pt p .unit) (stock head n)))) := by
  rw [stock,hsep_exists]
  apply upper_exists
  intro x
  cases n with
  | zero => simpa only [stock,hsep_emp] using pop_cell head p x .unit emp
  | succ n =>
    simp only [stock,hsep_exists]
    apply upper_exists
    intro y
    exact (pop_cell head p x y (stock y n)).weaken
      (fun _ u => upper_atom.mpr fun _ m => ⟨y,upper_atom.mp u m⟩)


/-- Each call to the voucher issuer enqueues one old link in a
new cell and decrements the remaining issue count. -/
def issue (head count : Value Loc) : Cmd Loc :=
  [cmd| while: 0 < *count do (*head := alloc(*head) ;; *count := *count - 1)]

theorem issue_source :
    Source (fun ι : Fin 2 → Loc => issue (.loc (ι 0)) (.loc (ι 1))) := by
  unfold issue
  cmd_source

theorem issue_spec (count : Value Loc) (n m : Nat) :
    Triple (Upper (Atom (hsep (stock head m) (pt count (.int n))))) (issue head count)
      (Upper (Atom (hsep (stock head (m+n)) (pt count (.int 0))))) := by
  induction n generalizing m with
  | zero =>
    apply loop_done
    intro u a
    apply upper_atom.mpr
    intro h v
    have cells := upper_atom.mp a v
    rw [hsep_comm] at cells
    simp [less,val,load_cell cells]
  | succ n ih =>
    have add := frame (push head m) (.alloc (.val _) (.load (.val _)))
      (pt count (.int (n+1)))
    rw [resource_upper_atom,resource_upper_atom] at add
    have subOne :
        Triple (Upper (Atom (hsep (stock head (m+1)) (pt count (.int (n+1))))))
          [cmd| *count := *count - 1]
          (Upper (Atom (hsep (stock head (m+1)) (pt count (.int n))))) := by
      rw [hsep_comm,hsep_comm (stock head (m+1)) (pt count (.int n))]
      apply assign_upper
      intro h a
      exact ⟨rfl,by simp [sub,arith,load_cell a,val]⟩
    unfold issue at *
    rw [show m + n.succ = m+1+n by omega]
    refine loop_more ?_ (add.bind subOne) (ih (m+1))
    intro u a
    apply upper_atom.mpr
    intro h v
    have cells := upper_atom.mp a v
    rw [hsep_comm] at cells
    simp [less,val,load_cell cells]

/-- A head of a nonempty chain always contains an address. A missing
or non-address link is not licensed by the representation. -/
private theorem node {x : Value Loc} {g : Heap Loc} {n : Nat}
    (m : stock x n g) : x ≠ .unit := by
  suffices ∃ t, x = .loc t by obtain ⟨_,rfl⟩ := this; simp
  cases n with
  | zero => exact pt_address m
  | succ n =>
    obtain ⟨_,_,_,_,_,p,_⟩ := m
    exact pt_address p

theorem more (n : Nat) (F : HProp Loc) :
    Upper (Atom (hsep (stock head n) F)) ⊢ᶜ
      Upper (Atom (fun h => [operand| (*head == #()) == #false] h =
        some (.bool (decide (n ≠ 0))))) := by
  intro r u
  apply upper_atom.mpr
  intro h t
  have cells := upper_atom.mp u t
  cases n with
  | zero =>
    rw [stock] at cells
    simp [equal,load_cell cells,val]
  | succ n =>
    rw [stock,hsep_comm,hsep_exists] at cells
    obtain ⟨x,k⟩ := cells
    rw [hsep_comm,hsep_assoc] at k
    have read := load_cell k
    obtain ⟨_,_,_,_,_,_,_,_,_,next,_⟩ := k
    simp [equal,read,val,node next]

end Cmd.Vouchers
end
end CSL
