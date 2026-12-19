import CSL.Opacity

/-! Finite observations of heap-dependent allocation. A partial table
records positive offers, not a deterministic function or an enumeration
of locations. To extend it we rename a whole policy, hence preserve its
answers at every previously recorded heap. -/
namespace CSL.HeapLang
noncomputable section
open Classical
variable {Loc I : Type}

namespace Renaming

/-- A finite set of identities suffices to fix the data of an experiment.
The property being transported can also mention input and output rows. -/
def Supported (P : Renaming Loc → Prop) : Prop :=
  ∃ xs : List Loc, ∀ s : Renaming Loc, (∀ p ∈ xs, s.loc p = p) → P s

namespace Supported

theorem bind {P Q R : Renaming Loc → Prop} (u : Supported P) (v : Supported Q)
    (f : ∀ s, P s → Q s → R s) : Supported R := by
  obtain ⟨xs,h⟩ := u
  obtain ⟨ys,g⟩ := v
  exact ⟨xs ++ ys,fun s k => f s (h s fun p m => k p (List.mem_append_left _ m))
    (g s fun p m => k p (List.mem_append_right _ m))⟩

theorem and {P Q : Renaming Loc → Prop} (u : Supported P) (v : Supported Q) :
    Supported (fun s => P s ∧ Q s) := u.bind v (fun _ => And.intro)

theorem all {A : Type} (xs : List A) (P : A → Renaming Loc → Prop)
    (h : ∀ x, Supported (P x)) : Supported (fun s => ∀ x ∈ xs, P x s) := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    apply (h x).bind ih
    intro s a b y hy
    rcases List.mem_cons.mp hy with rfl | m
    · exact a
    · exact b y m

theorem location (p : Loc) : Supported (fun s => s.loc p = p) :=
  ⟨[p],fun _ f => f _ (by simp)⟩

theorem value (v : Value Loc) : Supported (fun s => s.act v = v) := by
  induction v with
  | loc p => exact ⟨[p],fun s f => congrArg Value.loc (f p (by simp))⟩
  | pair u v hu hv => exact hu.bind hv fun s a b => by simp [a,b]
  | _ => exact ⟨[],fun _ _ => rfl⟩

variable [InfiniteLoc Loc]

/-- Remember addresses in stored values, even if they are dangling
or nested inside pairs. Remembering just the domain is insufficient. -/
theorem storage (h : Heap Loc) : Supported (fun s => s.heap h = h) := by
  obtain ⟨xs,k⟩ := h.finite
  have fixed (p : Loc) : Supported (fun s => s.loc p = p ∧ (h.get p).map s.act = h.get p) := by
    cases e : h.get p with
    | none => exact ⟨[p],fun s f => ⟨f p (by simp),rfl⟩⟩
    | some w => exact (location p).bind (value w) fun _ a b => ⟨a,congrArg some b⟩
  obtain ⟨ys,u⟩ := all xs _ fixed
  refine ⟨ys,fun s f => Heap.ext fun p => ?_⟩
  by_cases m : p ∈ xs
  · obtain ⟨d,g⟩ := u s f p m
    change (h.get (s.loc p)).map s.act = _
    rw [d,g]
  · have n : s.loc p ∉ xs := by
      intro a
      exact m (((u s f _ a).1.symm.trans (s.loc_loc p)) ▸ a)
    change (h.get (s.loc p)).map s.act = _
    rw [k p m,k _ n]; rfl

theorem inputRow (x : Row Loc) : Supported (fun s => s.onRow x = x) :=
  (value x.1).bind (storage x.2) fun _ a b => Prod.ext a b

end Supported
end Renaming

namespace FiniteCover
open Renaming
variable [InfiniteLoc Loc] {win : I → Allocator Loc → Prop}

private def supplies (a : Allocator Loc) (t : List (Heap Loc × Loc)) : Prop :=
  ∀ hp ∈ t, a.offers hp.1 hp.2

/-- No finite family covers the policies that supply this table. -/
private def misses (win : I → Allocator Loc → Prop) (t : List (Heap Loc × Loc)) : Prop :=
  ∀ js : List I, ∃ a, supplies a t ∧ ∀ i ∈ js, ¬ win i a

private theorem extend_one
    (symm : Supported (fun s => ∀ i a, win i (s.policy a) → win i a))
    {t : List (Heap Loc × Loc)} (bad : misses win t) (h : Heap Loc) :
    ∃ p, misses win ((h,p) :: t) := by
  have table := Supported.all t
    (fun hp s => s.heap hp.1 = hp.1 ∧ s.loc hp.2 = hp.2)
    (fun hp => (Supported.storage hp.1).bind (Supported.location hp.2) fun _ => And.intro)
  obtain ⟨xs,f⟩ := symm.and ((Supported.storage h).and table)
  obtain ⟨q,hq⟩ := InfiniteLoc.fresh xs
  apply Classical.byContradiction; intro no
  have cover (p : Loc) : ∃ js : List I, ∀ a, supplies a ((h,p)::t) →
      ¬ (∀ i ∈ js, ¬ win i a) := by
    apply Classical.byContradiction; intro d
    refine no ⟨p,fun js => ?_⟩
    apply Classical.byContradiction; intro g
    exact d ⟨js,fun a m u => g ⟨a,m,u⟩⟩
  let sets (p) := Classical.choose (cover p)
  have covers (p) := Classical.choose_spec (cover p)
  obtain ⟨a,u,lost⟩ := bad ((q :: xs).flatMap sets)
  obtain ⟨p,off⟩ := a.ready h
  have part (r) (m : r ∈ q :: xs) : ∀ i ∈ sets r, ¬ win i a :=
    fun i w => lost i (List.mem_flatMap.mpr ⟨r,m,w⟩)
  by_cases m : p ∈ xs
  · apply covers p a _ (part p (List.mem_cons_of_mem _ m))
    intro hp e
    rcases List.mem_cons.mp e with rfl | e
    · exact off
    · exact u hp e
  · let s := swap p q
    have fixed (r) (w : r ∈ xs) : s.loc r = r := by
      have rp : r ≠ p := by rintro rfl; contradiction
      have rq : r ≠ q := by rintro rfl; contradiction
      simp [s,swap,rp,rq]
    obtain ⟨transport,same,keep⟩ := f s fixed
    apply covers q (s.policy a)
    · intro hp e
      rcases List.mem_cons.mp e with rfl | e
      · have g := (s.offers a h p).mpr off
        rw [same,show s.loc p = q from swap_left p q] at g
        exact g
      · obtain ⟨l,r⟩ := keep hp e
        have g := (s.offers a hp.1 hp.2).mpr (u hp e)
        rw [l,r] at g
        exact g
    · exact fun i w b => part q (by simp) i w (transport i a b)


private theorem extend_heaps
    (symm : Supported (fun s => ∀ i a, win i (s.policy a) → win i a))
    (hs : List (Heap Loc)) {t : List (Heap Loc × Loc)} (bad : misses win t) :
    ∃ u, misses win u ∧ t ⊆ u ∧ ∀ h ∈ hs, ∃ p, (h,p) ∈ u := by
  induction hs with
  | nil => exact ⟨t,bad,fun _ m => m,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,b,g,d⟩ := ih
    obtain ⟨p,r⟩ := extend_one symm b x
    refine ⟨_,r,fun _ m => List.mem_cons_of_mem _ (g m),?_⟩
    intro h e
    rcases List.mem_cons.mp e with rfl | e
    · exact ⟨p,by simp⟩
    · obtain ⟨q,k⟩ := d _ e
      exact ⟨q,List.mem_cons_of_mem _ k⟩

/-- Internal to the compactness proof. Close finite lists one step at a
time. No value, address or heap is required to have a numeric encoding. -/
private structure Layer (Loc : Type) [InfiniteLoc Loc] where
  values : List (Value Loc)
  heaps : List (Heap Loc)
  table : List (Heap Loc × Loc)

private def grow (n : Nat) (s : Layer Loc) (t : List (Heap Loc × Loc)) : Layer Loc where
  table := t
  values := s.values ++ [.unit,.bool true,.bool false,.int n,.int (.negSucc n)] ++
    s.table.map (fun hp => .loc hp.2) ++
    s.values.flatMap (fun v => s.values.map (Value.pair v)) ++
    s.values.flatMap (fun v => match v with | .pair x y => [x,y] | _ => []) ++
    s.heaps.flatMap (fun h => s.values.flatMap fun v =>
      match v with | .loc p => (h.get p).toList | _ => [])
  heaps := s.heaps ++ s.heaps.flatMap (fun h => s.values.flatMap fun v =>
    match v with
    | .loc p => h.put p none :: s.values.map (fun w => h.put p (some w))
    | _ => [])

private theorem layers
    (symm : Supported (fun s => ∀ i a, win i (s.policy a) → win i a))
    (bad : misses win []) (vs : List (Value Loc)) (hs : List (Heap Loc)) :
    ∃ s : Nat → Layer Loc, s 0 = ⟨vs,hs,[]⟩ ∧ (∀ n, misses win (s n).table) ∧
      ∀ n, s (n+1) = grow n (s n) (s (n+1)).table ∧
        (s n).table ⊆ (s (n+1)).table ∧ ∀ h ∈ (s n).heaps, ∃ p, (h,p) ∈ (s (n+1)).table := by
  let L := {l : Layer Loc // misses win l.table}
  have expand (l : L) := extend_heaps symm l.val.heaps l.property
  let next (n : Nat) (l : L) : L :=
    ⟨grow n l.val (Classical.choose (expand l)),(Classical.choose_spec (expand l)).1⟩
  let seq : Nat → L := Nat.rec ⟨⟨vs,hs,[]⟩,bad⟩ next
  exact ⟨fun n => (seq n).val,rfl,fun n => (seq n).property,fun n =>
    ⟨rfl,(Classical.choose_spec (expand (seq n))).2⟩⟩

/-- A policy with an increasing sequence of finite observations, closed
under the operations that a program can perform on its known data. -/
structure Limit (Loc : Type) [InfiniteLoc Loc] where
  policy : Allocator Loc
  value : Value Loc → Prop
  heap : Heap Loc → Prop
  stage : Nat → Allocator Loc → Prop
  earlier : ∀ {m n}, m ≤ n → ∀ a, stage n a → stage m a
  unit : value .unit
  bool : ∀ b, value (.bool b)
  int : ∀ i, value (.int i)
  pair : ∀ x y, value x → value y → value (.pair x y)
  split : ∀ x y, value (.pair x y) → value x ∧ value y
  get : ∀ h p v, heap h → value (.loc p) → h.get p = some v → value v
  put : ∀ h p w, heap h → value (.loc p) → (∀ v, w = some v → value v) → heap (h.put p w)
  offer : ∀ h p, heap h → policy.offers h p →
    value (.loc p) ∧ ∃ n, ∀ a, stage n a → a.offers h p

private theorem persists {A : Type} {f : Nat → List A} (step : ∀ i, f i ⊆ f (i+1))
    {m n : Nat} (e : m ≤ n) : f m ⊆ f n := by
  induction e with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => step _ (ih h)


/-- If no finite cover exists, even the next heap can always be assigned
an offer consistent with missing every finite list. The limiting policy
needs specified answers only on the closure of the initial data. -/
theorem limit_of_misses
    (symm : Supported (fun s => ∀ i a, win i (s.policy a) → win i a))
    (bad : ∀ js : List I, ∃ a, ∀ i ∈ js, ¬ win i a)
    (vs : List (Value Loc)) (hs : List (Heap Loc)) :
    ∃ d : Limit Loc, (∀ v ∈ vs, d.value v) ∧ (∀ h ∈ hs, d.heap h) ∧
      ∀ n (js : List I), ∃ a, d.stage n a ∧ ∀ i ∈ js, ¬ win i a := by
  have init : misses win [] := by
    intro js; obtain ⟨a,g⟩ := bad js; exact ⟨a,by simp [supplies],g⟩
  obtain ⟨s,base,lost,next⟩ := layers symm init vs hs
  have mv {i n : Nat} (e : i ≤ n) : (s i).values ⊆ (s n).values := by
    apply persists (f := fun j => (s j).values) _ e
    intro j v h
    rw [(next j).1]
    simp only [grow,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl h))))
  have mh {i n : Nat} (e : i ≤ n) : (s i).heaps ⊆ (s n).heaps := by
    apply persists (f := fun j => (s j).heaps) _ e
    intro j w h
    rw [(next j).1]
    exact List.mem_append_left _ h
  let V (v) := ∃ n, v ∈ (s n).values
  let H (h) := ∃ n, h ∈ (s n).heaps
  let a : Allocator Loc := {
    offers := fun h p => if H h then ∃ n, (h,p) ∈ (s n).table else h.get p = none
    ready := by
      intro h
      split
      · rename_i m
        obtain ⟨n,u⟩ := m
        obtain ⟨p,g⟩ := (next n).2.2 h u
        exact ⟨p,_,g⟩
      · exact h.fresh
    clear := by
      intro h p
      split
      · rintro ⟨n,m⟩
        obtain ⟨b,g,_⟩ := lost n []
        exact b.clear (g _ m)
      · exact id
  }
  have lit (n : Nat) (v : Value Loc)
      (u : v ∈ [.unit,.bool true,.bool false,.int n,.int (.negSucc n)]) : V v := by
    refine ⟨n+1,?_⟩
    rw [(next n).1]
    simp only [grow,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr u))))
  refine ⟨{
    policy := a
    value := V
    heap := H
    stage := fun n b => supplies b (s n).table
    earlier := ?_
    unit := lit 0 _ (by simp)
    bool := fun b => lit 0 _ (by cases b <;> simp)
    int := ?_
    pair := ?_
    split := ?_
    get := ?_
    put := ?_
    offer := ?_
  },fun v e => ⟨0,by rw [base]; exact e⟩,fun h e => ⟨0,by rw [base]; exact e⟩,lost⟩
  · intro i n e b u hp m
    exact u hp (persists (f := fun j => (s j).table) (fun j => (next j).2.1) e m)
  · rintro (n|n)
    · exact lit n _ (by simp)
    · exact lit n _ (by simp)
  · rintro x y ⟨i,u⟩ ⟨j,v⟩
    refine ⟨i+j+1,?_⟩
    rw [(next (i+j)).1]
    simp only [grow,List.mem_append]
    exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨x,mv (Nat.le_add_right i j) u,
      List.mem_map.mpr ⟨y,mv (Nat.le_add_left j i) v,rfl⟩⟩)))
  · rintro x y ⟨n,u⟩
    have parts (z) (m : z ∈ [x,y]) : V z := by
      refine ⟨n+1,?_⟩
      rw [(next n).1]
      simp only [grow,List.mem_append]
      exact .inl (.inr (List.mem_flatMap.mpr ⟨_,u,m⟩))
    exact ⟨parts _ (by simp),parts _ (by simp)⟩
  · rintro h p v ⟨i,u⟩ ⟨j,w⟩ e
    refine ⟨i+j+1,?_⟩
    rw [(next (i+j)).1]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨h,mh (Nat.le_add_right i j) u,
      List.mem_flatMap.mpr ⟨.loc p,mv (Nat.le_add_left j i) w,?_⟩⟩)
    simp [e]
  · rintro h p w ⟨i,u⟩ ⟨j,v⟩ k
    obtain ⟨l,d⟩ : ∃ l, ∀ x, w = some x → x ∈ (s l).values := by
      cases w with
      | none => exact ⟨0,by simp⟩
      | some x =>
        obtain ⟨l,r⟩ := k x rfl
        exact ⟨l,by rintro y e; cases Option.some.inj e; exact r⟩
    let n := i+j+l
    refine ⟨n+1,?_⟩
    rw [(next n).1]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨h,mh (n := n) (by omega) u,
      List.mem_flatMap.mpr ⟨.loc p,mv (n := n) (by omega) v,?_⟩⟩)
    cases w with
    | none => exact List.mem_cons_self
    | some x =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,mv (n := n) (by omega) (d x rfl),rfl⟩)
  · intro h p m u
    change (if H h then ∃ n, (h,p) ∈ (s n).table else h.get p = none) at u
    rw [ite_eq_left m] at u
    obtain ⟨n,w⟩ := u
    refine ⟨⟨n+1,?_⟩,n,fun _ g => g _ w⟩
    rw [(next n).1]
    simp only [grow,List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_,w,rfl⟩))))

end FiniteCover
end
end CSL.HeapLang
