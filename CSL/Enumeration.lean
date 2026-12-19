import Std

/-! A proof of countability for the closure of a finite list of
operations with a natural number index and up to three operands. It acts
on existing elements of A, without an expression tree. -/
namespace CSL
noncomputable section
open Classical

private theorem onto_pairs : ∃ get : Nat → Nat × Nat, Function.Surjective get := by
  let put (x : Nat × Nat) := (x.1 + x.2) * (x.1 + x.2) + x.1
  have lt (a b c d : Nat) (h : a+b < c+d) : put (a,b) < put (c,d) := by
    have t := Nat.mul_le_mul h h
    dsimp [put]
    simp only [Nat.succ_mul,Nat.mul_succ] at t
    omega
  have inj : Function.Injective put := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have f : a+b = c+d := by
      rcases Nat.lt_trichotomy (a+b) (c+d) with h|h|h
      · exact False.elim (Nat.ne_of_lt (lt a b c d h) e)
      · exact h
      · exact False.elim (Nat.ne_of_lt (lt c d a b h) e.symm)
    dsimp [put] at e
    rw [f] at e
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  let get (n) := if h : ∃ p, put p = n then Classical.choose h else (0,0)
  refine ⟨get,?_⟩
  intro p
  refine ⟨put p,?_⟩
  have h : ∃ q, put q = put p := ⟨p,rfl⟩
  simp only [get,dite_eq_left h]
  exact inj (Classical.choose_spec h)

/-- No cardinality assumption on A. Every operation in the list can
be applied with an arbitrary natural parameter to any listed operands. -/
theorem enumerate_closure {A : Type} (seed : A) (ops : List (Nat → A → A → A → A))
    {P : A → Prop} (init : P seed)
    (valid : ∀ op ∈ ops, ∀ n a b c, P a → P b → P c → P (op n a b c)) :
    ∃ b : Nat → A, (∀ i, P (b i)) ∧ (∃ i, b i = seed) ∧
      ∀ op ∈ ops, ∀ n i j k, ∃ l, b l = op n (b i) (b j) (b k) := by
  obtain ⟨get,onto⟩ := onto_pairs
  let step (u : Nat → A) (c : Nat) :=
    let (m,x) := get c
    let (n,y) := get x
    let (i,z) := get y
    let (j,k) := get z
    if m = 0 then u x else
      (ops[m-1]?.getD (fun _ _ _ _ => seed)) n (u i) (u j) (u k)
  let layer : Nat → Nat → A := Nat.rec (fun _ => seed) (fun _ => step)
  have lift (d e : Nat) (le : d ≤ e) (i : Nat) : ∃ j, layer e j = layer d i := by
    induction le with
    | refl => exact ⟨i,rfl⟩
    | @step e _ ih =>
      obtain ⟨j,h⟩ := ih
      obtain ⟨k,g⟩ := onto (0,j)
      exact ⟨k,by change step (layer e) k = _; simp [step,g,h]⟩
  have inv (d i : Nat) : P (layer d i) := by
    induction d generalizing i with
    | zero => exact init
    | succ d ih =>
      change P (step (layer d) i)
      simp only [step]
      split
      · exact ih _
      · cases e : ops[(get i).1-1]? with
        | none => exact init
        | some op =>
          exact valid op (List.mem_iff_getElem?.mpr ⟨_,e⟩) _ _ _ _ (ih _) (ih _) (ih _)
  let b (n : Nat) := layer (get n).1 (get n).2
  obtain ⟨start,h⟩ := onto (0,0)
  refine ⟨b,fun i => inv _ _,⟨start,by simp only [b,h]; rfl⟩,?_⟩
  intro op m param i j k
  obtain ⟨index,which⟩ := List.mem_iff_getElem?.mp m
  let d := (get i).1 + (get j).1 + (get k).1
  obtain ⟨x,u⟩ := lift _ d (by unfold d; omega : (get i).1 ≤ d) (get i).2
  obtain ⟨y,v⟩ := lift _ d (by unfold d; omega : (get j).1 ≤ d) (get j).2
  obtain ⟨z,w⟩ := lift _ d (by unfold d; omega : (get k).1 ≤ d) (get k).2
  obtain ⟨r,s⟩ := onto (y,z)
  obtain ⟨t,a⟩ := onto (x,r)
  obtain ⟨p,e⟩ := onto (param,t)
  obtain ⟨q,f⟩ := onto (index+1,p)
  obtain ⟨l,g⟩ := onto (d+1,q)
  refine ⟨l,?_⟩
  simp only [b,g]
  change step (layer d) q = _
  simp [step,f,e,a,s,which,u,v,w]

end
end CSL
