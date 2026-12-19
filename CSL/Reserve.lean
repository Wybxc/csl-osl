import CSL.FiniteCover
import CSL.Reflection

/-! Reserve a cell without changing what the library can observe.
A sequence of finite permutations converges on every individual row.
We transport whole policies in both directions. The finite witness
theorem then transports *all* exits, without a finiteness hypothesis
on result sets, values in use across executions, or policy offers. -/
namespace CSL.HeapLang
noncomputable section
open Classical FiniteCover

variable {Loc A : Type} [InfiniteLoc Loc]

namespace Reserve

private def move (s : Nat → Renaming Loc) (act : Renaming Loc → A → A)
    (x : A) (n : Nat) : A := Nat.rec x (fun i v => act (s i) v) n

omit [InfiniteLoc Loc] in
private theorem move_step (s : Nat → Renaming Loc) (act : Renaming Loc → A → A)
    (x : A) (n : Nat) : move s act x (n+1) = act (s n) (move s act x n) := rfl

private def Settles (f : Nat → A) (y : A) : Prop := ∃ N, ∀ n ≥ N, f n = y

private theorem distinct (xs : List Loc) :
    ∃ r : Nat → Loc, (∀ i, r i ∉ xs) ∧ ∀ i j, i < j → r i ≠ r j := by
  let pick (l : List Loc) := Classical.choose (InfiniteLoc.fresh l)
  let used : Nat → List Loc := Nat.rec xs (fun _ l => pick l :: l)
  have inc {i j} (h : i ≤ j) : used i ⊆ used j := by
    induction h with
    | refl => exact fun _ m => m
    | step _ ih => exact fun _ m => List.mem_cons_of_mem _ (ih m)
  refine ⟨fun i => pick (used i),fun i m =>
    choose_spec (InfiniteLoc.fresh (used i)) (inc (Nat.zero_le i) m),?_⟩
  intro i j h e
  have k : pick (used i) ∈ used (i+1) := List.mem_cons_self
  change pick (used i) = pick (used j) at e
  have m := inc h k
  rw [e] at m
  exact choose_spec (InfiniteLoc.fresh (used j)) m

/-- The protected names are fixed throughout. Each other name passes
through the reserved slot at most once and then stays put. -/
private theorem shifts (xs : List Loc) (p : Loc) (spare : p ∉ xs) :
    ∃ s : Nat → Renaming Loc, (∀ n q, q ∈ xs → (s n).loc q = q) ∧
      (∀ ys : List Loc, ∀ N : Nat, ∃ n ≥ N, (s n).loc p ∉ ys) ∧
      (∀ t, t ≠ p → ∃ q, Settles (move s Renaming.loc q) t) ∧
      ∀ q, ∃ t, t ≠ p ∧ Settles (move s Renaming.loc q) t := by
  obtain ⟨r,free,sep⟩ := distinct (p :: xs)
  let s (i) := swap p (r i)
  have ne (i) : r i ≠ p := fun e => free i (List.mem_cons.mpr (.inl e))
  have stay (i j) (h : i < j) : (s j).loc (r i) = r i := by
    simp [s,swap,ne i,sep i j h]
  refine ⟨s,?_,?_,?_,?_⟩
  · intro i q m
    have a : q ≠ p := fun e => spare (e ▸ m)
    have b : q ≠ r i := fun e => free i (List.mem_cons_of_mem _ (e ▸ m))
    simp [s,swap,a,b]
  · have outside (ys : List Loc) : ∃ k, ∀ n ≥ k, r n ∉ ys := by
      induction ys with
      | nil => exact ⟨0,by simp⟩
      | cons q ys ih =>
        obtain ⟨k,h⟩ := ih
        by_cases e : ∃ j, r j = q
        · obtain ⟨j,rfl⟩ := e
          exact ⟨k+j+1,fun n a => by
            simp [h n (by omega),(sep j n (by omega)).symm]⟩
        exact ⟨k,fun n a => by simp [h n a,show r n ≠ q from fun m => e ⟨n,m⟩]⟩
    intro ys N
    obtain ⟨k,h⟩ := outside ys
    exact ⟨N+k,by omega,by rw [show (s (N+k)).loc p = r (N+k) from swap_left ..]
                           exact h (N+k) (by omega)⟩
  · intro t h
    have tail : ∃ i, ∀ j ≥ i, (s j).loc t = t := by
      by_cases e : ∃ i, r i = t
      · obtain ⟨i,rfl⟩ := e
        exact ⟨i+1,fun j lt => stay i j lt⟩
      exact ⟨0,fun j _ => by simp [s,swap,h,show t ≠ r j from fun m => e ⟨j,m.symm⟩]⟩
    have onto (i) (v : Loc) : ∃ q, move s Renaming.loc q i = v := by
      induction i generalizing v with
      | zero => exact ⟨v,rfl⟩
      | succ i ih =>
        obtain ⟨q,g⟩ := ih ((s i).loc v)
        exact ⟨q,by rw [move_step,g,Renaming.loc_loc]⟩
    obtain ⟨i,stable⟩ := tail
    obtain ⟨q,hq⟩ := onto i t
    refine ⟨q,i,fun j le => ?_⟩
    induction le with
    | refl => exact hq
    | step le ih => rw [move_step,ih,stable _ le]
  intro q
  let path := move s Renaming.loc q
  have step (n) : path (n+1) = (s n).loc (path n) := rfl
  by_cases hits : ∃ i, path i = p
  · obtain ⟨i,h⟩ := hits
    refine ⟨r i,ne i,i+1,?_⟩
    intro j a
    change path j = _
    induction a with
    | refl => rw [step,h]; exact swap_left ..
    | step lt ih => rw [step,ih,stay i _ lt]
  · refine ⟨q,fun e => hits ⟨0,e⟩,0,fun j hj => ?_⟩
    clear hj
    change path j = _
    induction j with
    | zero => rfl
    | succ j ih =>
      have a : path j ≠ p := fun e => hits ⟨j,e⟩
      have b : path j ≠ r j := by
        intro e
        apply hits
        exact ⟨j+1,by rw [step,e]; simp [s,swap,ne j]⟩
      rw [step,← ih]
      simp [s,swap,a,b]

/-- The finite permutations agree eventually on each location. The
maps on values and heaps are determined by the same permutations. -/
private structure Shift (p : Loc) where
  s : Nat → Renaming Loc
  loc : Loc → Loc
  fresh : ∀ q, loc q ≠ p
  onto : ∀ t, t ≠ p → ∃ q, loc q = t
  limit : ∀ q, Settles (move s Renaming.loc q) (loc q)

variable {p : Loc} (d : Shift p)

namespace Shift

private def val : Value Loc → Value Loc
  | .unit => .unit
  | .int i => .int i
  | .bool b => .bool b
  | .loc q => .loc (d.loc q)
  | .pair x y => .pair (val x) (val y)

omit [InfiniteLoc Loc] in
private theorem val_limit (x : Value Loc) :
    Settles (move d.s Renaming.act x) (d.val x) := by
  induction x with
  | loc q =>
    obtain ⟨i,h⟩ := d.limit q
    refine ⟨i,fun n k => ?_⟩
    have e : move d.s Renaming.act (.loc q) n =
        .loc (move d.s Renaming.loc q n) := by
      clear k; induction n with
      | zero => rfl
      | succ n ih => exact congrArg (d.s n).act ih
    rw [e,h n k]; rfl
  | pair x y u v =>
    obtain ⟨i,h⟩ := u
    obtain ⟨j,g⟩ := v
    refine ⟨i+j,fun n k => ?_⟩
    have e : move d.s Renaming.act (.pair x y) n =
        .pair (move d.s Renaming.act x n) (move d.s Renaming.act y n) := by
      clear k; induction n with
      | zero => rfl
      | succ n ih => exact congrArg (d.s n).act ih
    rw [e,h n (by omega),g n (by omega)]; rfl
  | _ =>
    refine ⟨0,fun n hn => ?_⟩
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (d.s n).act ih

private theorem at_key (h : Heap Loc) (q : Loc) (n : Nat) :
    (move d.s (fun s => s.heap) h n).get (move d.s Renaming.loc q n) =
      (h.get q).map (fun v => move d.s Renaming.act v n) := by
  induction n with
  | zero =>
    change h.get q = (h.get q).map id
    cases h.get q <;> rfl
  | succ n ih =>
    rw [move_step,move_step,Renaming.get,ih]; cases h.get q <;> rfl

omit [InfiniteLoc Loc] in
private theorem option_limit (w : Option (Value Loc)) :
    Settles (fun n => w.map (fun v => move d.s Renaming.act v n)) (w.map d.val) := by
  cases w with
  | none => exact ⟨0,fun _ _ => rfl⟩
  | some v =>
    obtain ⟨i,f⟩ := d.val_limit v
    exact ⟨i,fun n h => congrArg some (f n h)⟩

private theorem put_limit {h g : Heap Loc}
    (e : Settles (move d.s (fun s => s.heap) h) g) (q : Loc) (w : Option (Value Loc)) :
    Settles (move d.s (fun s => s.heap) (h.put q w)) (g.put (d.loc q) (w.map d.val)) := by
  have step (n) : move d.s (fun s => s.heap) (h.put q w) n =
      (move d.s (fun s => s.heap) h n).put (move d.s Renaming.loc q n)
        (w.map (fun v => move d.s Renaming.act v n)) := by
    induction n with
    | zero => cases w <;> rfl
    | succ n ih =>
      rw [move_step,ih,Renaming.put]
      cases w <;> rfl
  obtain ⟨i,u⟩ := e
  obtain ⟨j,v⟩ := d.limit q
  obtain ⟨k,t⟩ := d.option_limit w
  exact ⟨i+j+k,fun n hn => by
    rw [step,u n (by omega),v n (by omega)]
    exact congrArg (g.put (d.loc q)) (t n (by omega))⟩

private theorem settles_heap (h : Heap Loc) :
    ∃ g : Heap Loc, g.get p = none ∧ Settles (move d.s (fun s => s.heap) h) g := by
  obtain ⟨xs,fin⟩ := h.finite
  induction xs generalizing h with
  | nil =>
    have empty : h = Heap.emp := Heap.ext fun q => fin q (by simp)
    subst h
    refine ⟨Heap.emp,rfl,0,fun n hn => ?_⟩
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [move_step,ih,Renaming.emp]
  | cons q xs ih =>
    have small (r) (m : r ∉ xs) : (h.put q none).get r = none := by
      by_cases e : r = q
      · subst r; exact Heap.get_put ..
      rw [Heap.get_other _ _ e,fin r (by simp [e,m])]
    obtain ⟨g,free,m⟩ := ih _ small
    have t := d.put_limit m q (h.get q)
    rw [Heap.put_put,Heap.put_same (rfl : h.get q = h.get q)] at t
    exact ⟨_,(Heap.get_other g _ (d.fresh q).symm).trans free,t⟩

private def heap (h : Heap Loc) := Classical.choose (d.settles_heap h)

private theorem clear (h : Heap Loc) : (d.heap h).get p = none :=
  (choose_spec (d.settles_heap h)).1

private theorem heap_limit (h : Heap Loc) :
    Settles (move d.s (fun s => s.heap) h) (d.heap h) :=
  (choose_spec (d.settles_heap h)).2

private theorem get (h : Heap Loc) (q : Loc) :
    (d.heap h).get (d.loc q) = (h.get q).map d.val := by
  obtain ⟨i,v⟩ := d.heap_limit h
  obtain ⟨j,u⟩ := d.limit q
  obtain ⟨k,t⟩ := d.option_limit (h.get q)
  have f := d.at_key h q (i+j+k)
  rw [v _ (by omega),u _ (by omega)] at f
  exact f.trans (t (i+j+k) (by omega))

private theorem put (h : Heap Loc) (q : Loc) (w : Option (Value Loc)) :
    d.heap (h.put q w) = (d.heap h).put (d.loc q) (w.map d.val) := by
  obtain ⟨i,u⟩ := d.heap_limit (h.put q w)
  obtain ⟨j,v⟩ := d.put_limit (d.heap_limit h) q w
  exact (u (i+j) (by omega)).symm.trans (v _ (by omega))

private theorem heap_inj {h g : Heap Loc} (e : d.heap h = d.heap g) : h = g := by
  obtain ⟨i,u⟩ := d.heap_limit h
  obtain ⟨j,v⟩ := d.heap_limit g
  have eq : move d.s (fun s => s.heap) h (i+j) = move d.s (fun s => s.heap) g (i+j) :=
    (u _ (by omega)).trans (e.trans (v _ (by omega)).symm)
  suffices ∀ n, move d.s (fun s => s.heap) h n = move d.s (fun s => s.heap) g n → h = g from
    this (i+j) eq
  intro n
  induction n with
  | zero => exact id
  | succ n ih =>
    intro f
    rw [move_step,move_step] at f
    exact ih (by simpa using congrArg (d.s n).heap f)

private def row (x : Row Loc) : Row Loc := (d.val x.1,d.heap x.2)

private theorem row_limit (x : Row Loc) :
    Settles (move d.s (fun s => s.onRow) x) (d.row x) := by
  have pair (n) : move d.s (fun s => s.onRow) x n =
      (move d.s Renaming.act x.1 n,move d.s (fun s => s.heap) x.2 n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [move_step,ih]; rfl
  obtain ⟨i,h⟩ := d.val_limit x.1
  obtain ⟨j,g⟩ := d.heap_limit x.2
  exact ⟨i+j,fun n hn => by rw [pair,h n (by omega),g n (by omega)]; rfl⟩

private theorem outcome_limit (z : Option (Row Loc)) :
    Settles (fun n => z.map (fun y => move d.s (fun s => s.onRow) y n)) (z.map d.row) := by
  cases z with
  | none => exact ⟨0,fun _ _ => rfl⟩
  | some y =>
    obtain ⟨n,h⟩ := d.row_limit y
    exact ⟨n,fun m k => congrArg some (h m k)⟩

/-- On any heap in the image, erase the reserved slot and use
precisely the transported offers. Only unrelated heaps need a fallback.
This single policy works for all cell contents, even across rows. -/
private def policy (a : Allocator Loc) : Allocator Loc where
  offers g t :=
    if ∃ h, d.heap h = g.put p none then
      ∃ h q, d.heap h = g.put p none ∧ d.loc q = t ∧ a.offers h q
    else g.get t = none
  ready g := by
    split
    · next m =>
      obtain ⟨h,e⟩ := m
      obtain ⟨q,u⟩ := a.ready h
      exact ⟨d.loc q,h,q,e,rfl,u⟩
    · exact g.fresh
  clear := by
    intro g t; split
    · rintro ⟨h,q,e,rfl,u⟩
      have eq := d.get h q
      rw [e,Heap.get_other _ _ (d.fresh _),a.clear u] at eq
      exact eq
    · exact id

private theorem offers (a : Allocator Loc) (w : Value Loc) (h : Heap Loc) (t : Loc) :
    ((d.policy a).down (Heap.cell p w)).offers (d.heap h) t ↔
      ∃ q, d.loc q = t ∧ a.offers h q := by
  have e := d.clear h
  have k := (Heap.emp_disj (d.heap h)).put e (some w)
  have rm : ((d.heap h).join (Heap.cell p w)).put p none = d.heap h := by
    rw [Heap.cell,Heap.join_comm k.symm,Heap.put_join e,Heap.put_put,
      Heap.put_same (Heap.get_emp p),Heap.emp_join]
  rw [Allocator.down_offers _ (show (d.heap h).disj (Heap.cell p w) from k.symm)]
  unfold policy
  dsimp only
  rw [rm,ite_eq_left (show ∃ g, d.heap g = d.heap h from ⟨h,rfl⟩)]
  constructor
  · rintro ⟨g,q,u,m,v⟩
    cases d.heap_inj u
    exact ⟨q,m,v⟩
  · rintro ⟨q,m,v⟩
    exact ⟨h,q,rfl,m,v⟩

/-- Pull back through the first n swaps, in the opposite order. -/
private def pull (a : Allocator Loc) (n : Nat) : Allocator Loc :=
  Nat.rec (motive := fun _ => Allocator Loc → Allocator Loc)
    id (fun i f b => f ((d.s i).policy b)) n a

private theorem pull_offers (b : Allocator Loc) (h : Heap Loc) (q : Loc) (n : Nat) :
    (d.pull b n).offers h q ↔
      b.offers (move d.s (fun s => s.heap) h n) (move d.s Renaming.loc q n) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change (d.pull ((d.s n).policy b) n).offers h q ↔ _
    rw [ih]; rfl

private theorem move_offers (a : Allocator Loc) (h : Heap Loc) (q : Loc) (n : Nat) :
    (move d.s (fun s => s.policy) a n).offers
      (move d.s (fun s => s.heap) h n) (move d.s Renaming.loc q n) ↔ a.offers h q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [move_step,move_step,move_step,Renaming.offers,ih]

variable {c : Comp Loc}

private theorem move_run (code : ∀ i, (d.s i).Related c c)
    (x : Row Loc) (a : Allocator Loc) (z : Option (Row Loc)) (n : Nat) :
    c x a z ↔ c (move d.s (fun s => s.onRow) x n) (move d.s (fun s => s.policy) a n)
      (z.map fun y => move d.s (fun s => s.onRow) y n) := by
  induction n with
  | zero => cases z <;> rfl
  | succ n ih =>
    rw [ih,code n]
    cases z <;> rfl

private theorem pull_run (code : ∀ i, (d.s i).Related c c)
    (x : Row Loc) (b : Allocator Loc) (z : Option (Row Loc)) (n : Nat) :
    c x (d.pull b n) z ↔ c (move d.s (fun s => s.onRow) x n) b
      (z.map fun y => move d.s (fun s => s.onRow) y n) := by
  induction n generalizing b with
  | zero => cases z <;> rfl
  | succ n ih =>
    change c x (d.pull ((d.s n).policy b) n) z ↔ _
    rw [ih,move_step]
    generalize move d.s (fun s => s.onRow) x n = y
    rw [code n ((d.s n).onRow y) b,Renaming.row_row]
    cases z with
    | none => rfl
    | some t =>
      rw [Option.map_some,Option.map_some,Option.map_some,move_step,Renaming.row_row]

/-- Pull the external policy through successively longer finite
permutations. Every source offer is present from some stage on. -/
private def source (a b : Allocator Loc)
    (link : ∀ h t, b.offers (d.heap h) t ↔ ∃ q, d.loc q = t ∧ a.offers h q) : Limit Loc where
  policy := a
  value _ := True
  heap _ := True
  stage i c := ∃ n ≥ i, c = d.pull b n
  earlier := by
    rintro i j l b ⟨n,m,e⟩
    exact ⟨n,Nat.le_trans l m,e⟩
  unit := trivial
  bool _ := trivial
  int _ := trivial
  pair _ _ _ _ := trivial
  split _ _ _ := ⟨trivial,trivial⟩
  get _ _ _ _ _ _ := trivial
  put _ _ _ _ _ _ := trivial
  offer := by
    intro h q _ u
    obtain ⟨i,hh⟩ := d.heap_limit h
    obtain ⟨j,hq⟩ := d.limit q
    refine ⟨trivial,i+j,?_⟩
    rintro b ⟨n,hn,rfl⟩
    rw [d.pull_offers,hh n (by omega),hq n (by omega),link]
    exact ⟨q,rfl,u⟩

/-- In the other direction all intermediate values and heaps stay in
the image. This is why offer matching only on that image suffices. -/
private def target (a b : Allocator Loc)
    (link : ∀ h t, b.offers (d.heap h) t ↔ ∃ q, d.loc q = t ∧ a.offers h q) : Limit Loc where
  policy := b
  value v := ∃ u, d.val u = v
  heap h := ∃ g, d.heap g = h
  stage i b := ∃ n ≥ i, b = move d.s (fun s => s.policy) a n
  earlier := by
    rintro i j l b ⟨n,m,e⟩
    exact ⟨n,Nat.le_trans l m,e⟩
  unit := ⟨.unit,rfl⟩
  bool b := ⟨.bool b,rfl⟩
  int i := ⟨.int i,rfl⟩
  pair := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨.pair x y,rfl⟩
  split := by
    rintro _ _ ⟨v,e⟩
    cases v <;> simp only [val,reduceCtorEq,Value.pair.injEq] at e
    exact ⟨⟨_,e.1⟩,_,e.2⟩
  get := by
    rintro _ q v ⟨h,rfl⟩ ⟨u,e⟩ m
    cases u <;> simp only [val,reduceCtorEq,Value.loc.injEq] at e
    subst q
    rw [d.get] at m
    cases g : h.get _ with
    | none => rw [g] at m; contradiction
    | some x => rw [g] at m; exact ⟨x,Option.some.inj m⟩
  put := by
    rintro _ q t ⟨h,rfl⟩ ⟨u,e⟩ v
    cases u <;> simp only [val,reduceCtorEq,Value.loc.injEq] at e
    subst q
    cases t with
    | none => exact ⟨_,d.put h _ none⟩
    | some r =>
      obtain ⟨x,rfl⟩ := v r rfl
      exact ⟨_,d.put h _ (some x)⟩
  offer := by
    rintro _ t ⟨h,rfl⟩ u
    obtain ⟨q,rfl,g⟩ := (link h t).mp u
    obtain ⟨i,hh⟩ := d.heap_limit h
    obtain ⟨j,hq⟩ := d.limit q
    refine ⟨⟨.loc q,rfl⟩,i+j,?_⟩
    rintro b ⟨n,hn,rfl⟩
    rw [← hh n (by omega),← hq n (by omega),d.move_offers]
    exact g

/-- Use finite support for each membership proof separately. A common
finite stage for an entire (possibly infinite) outcome is unnecessary. -/
private theorem transport (k : Var → Expr Loc) (x : Row Loc)
    (a b : Allocator Loc)
    (link : ∀ h t, b.offers (d.heap h) t ↔ ∃ q, d.loc q = t ∧ a.offers h q) (z : Option (Row Loc)) :
    fromInput k (d.row x) b z ↔
      ∃ t, fromInput k x a t ∧ z = t.map d.row := by
  have code (i) := fromInput_rename k (d.s i)
  obtain ⟨i,h⟩ := d.row_limit x
  constructor
  · intro run
    obtain ⟨range,j,v⟩ := fromInput_tracks k (d.target a b link) (d.row x)
      ⟨x.1,rfl⟩ ⟨x.2,rfl⟩ z run
    have pre : ∃ t : Option (Row Loc), z = t.map d.row := by
      cases z with
      | none => exact ⟨none,rfl⟩
      | some y =>
        obtain ⟨⟨b,u⟩,g,e⟩ := range y rfl
        exact ⟨some (b,g),congrArg some (Prod.ext u.symm e.symm)⟩
    obtain ⟨t,rfl⟩ := pre
    obtain ⟨l,f⟩ := d.outcome_limit t
    let n := i+j+l
    refine ⟨t,(d.move_run code x a t n).mpr ?_,rfl⟩
    have eq := f n (by unfold n; omega)
    dsimp only at eq
    rw [h n (by unfold n; omega),eq]
    exact v _ ⟨n,by unfold n; omega,rfl⟩
  · rintro ⟨t,run,rfl⟩
    obtain ⟨_,j,v⟩ := fromInput_tracks k (d.source a b link) x trivial trivial t run
    obtain ⟨l,f⟩ := d.outcome_limit t
    let n := i+j+l
    have r := (d.pull_run code x b t n).mp
      (v _ ⟨n,by unfold n; omega,rfl⟩)
    have eq := f n (by unfold n; omega)
    dsimp only at eq
    rw [h n (by unfold n; omega),eq] at r
    exact r

private theorem row_inj {x y : Row Loc} (e : d.row x = d.row y) : x = y := by
  obtain ⟨i,a⟩ := d.row_limit x
  obtain ⟨j,b⟩ := d.row_limit y
  have eq (n) : move d.s (fun s => s.onRow) x n = move d.s (fun s => s.onRow) y n → x = y := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro f
      rw [move_step,move_step] at f
      exact ih (by simpa using congrArg (d.s n).onRow f)
  exact eq (i+j) ((a _ (by omega)).trans (e.trans (b _ (by omega)).symm))

/-- Local simulation assumes safety and cannot establish this step.
Keep a concrete failing trace away from a fresh cell, then swap that
cell into the reserved slot without changing the renamed input. -/
private theorem lift_fault
    (escapes : ∀ ys : List Loc, ∀ N : Nat, ∃ n ≥ N, (d.s n).loc p ∉ ys)
    (k : Var → Expr Loc) (w : Value Loc) (x : Row Loc) (a : Allocator Loc)
    (run : fromInput k x a none) :
    fromInput k (attach (d.row x) (Heap.cell p w)) .allFree none := by
  have bad := (d.transport k x a _ (d.offers a w) none).mpr ⟨none,run,rfl⟩
  obtain ⟨ps,lift⟩ := (fromInput_prog k).lift_result bad
  obtain ⟨i,u⟩ := d.row_limit x
  obtain ⟨n,hn,fresh⟩ := escapes ps i
  let s := d.s n
  have stays : s.onRow (d.row x) = d.row x := by
    have v := u (n+1) (by omega)
    rw [move_step,u n hn] at v
    exact v
  have pushed := lift (Heap.cell (s.loc p) (s.act w))
    (fun q m => Heap.get_other Heap.emp _ (by rintro rfl; exact fresh m))
  have moved := (fromInput_prog k).allFree ((fromInput_rename k s _ _ _).mp pushed)
  have eq : s.onRow (attach (d.row x) (Heap.cell (s.loc p) (s.act w))) =
      attach (d.row x) (Heap.cell p w) := by
    have t : s.onRow (attach (d.row x) (Heap.cell (s.loc p) (s.act w))) =
        attach (s.onRow (d.row x)) (Heap.cell p w) := by
      simp [Renaming.onRow,attach,Renaming.join,Renaming.cell]
    rw [t,stays]
  rw [eq] at moved
  exact moved

/-- Any policy outside a protected cell induces one policy on the
original address space. The contents of this cell are fixed during a
single run. No change of policy between calls is being made. -/
private theorem recover (b : Allocator Loc) (w : Value Loc) :
    ∃ a : Allocator Loc, ∀ h t, (b.down (Heap.cell p w)).offers (d.heap h) t ↔
      ∃ q, d.loc q = t ∧ a.offers h q := by
  let c := b.down (Heap.cell p w)
  have outside {h t} (u : c.offers (d.heap h) t) : t ≠ p := by
    have sep : (d.heap h).disj (Heap.cell p w) :=
      ((Heap.emp_disj _).put (d.clear h) _).symm
    unfold c at u
    rw [b.down_offers sep] at u
    have free := b.clear u
    rintro rfl
    simpa using ((Heap.join_none ..).mp free).2
  let a : Allocator Loc :=
    { offers := fun h q => c.offers (d.heap h) (d.loc q)
      ready := by
        intro h
        obtain ⟨t,m⟩ := c.ready (d.heap h)
        obtain ⟨q,rfl⟩ := d.onto t (outside m)
        exact ⟨q,m⟩
      clear := by
        intro h q m
        have eq := c.clear m
        rw [d.get] at eq
        cases u : h.get q with
        | none => rfl
        | some v => rw [u] at eq; contradiction }
  refine ⟨a,fun h t => ⟨fun hit => ?_,?_⟩⟩
  · obtain ⟨q,rfl⟩ := d.onto t (outside hit)
    exact ⟨q,rfl,hit⟩
  · rintro ⟨q,rfl,hit⟩; exact hit

private theorem with_cell (a b : Allocator Loc) (w : Value Loc)
    (link : ∀ h t, (b.down (Heap.cell p w)).offers (d.heap h) t ↔
      ∃ q, d.loc q = t ∧ a.offers h q) (k : Var → Expr Loc) (x : Row Loc)
    (safe : ¬ fromInput k x a none) (z) :
    fromInput k (attach (d.row x) (Heap.cell p w)) b z ↔
      ∃ y, fromInput k x a (some y) ∧ z = some (attach (d.row y) (Heap.cell p w)) := by
  have r := d.transport k x a _ link
  have h : ¬ fromInput k (d.row x) (b.down (Heap.cell p w)) none := by
    intro bad
    obtain ⟨t,m,e⟩ := (r none).mp bad
    cases t
    · exact safe m
    · contradiction
  have sim := (fromInput_prog k).simulates b (d.row x) (Heap.cell p w)
    ((Heap.emp_disj _).put (d.clear x.2) _).symm h
  constructor
  · intro hit
    obtain ⟨y,run,rfl⟩ := sim.2 hit
    obtain ⟨t,m,e⟩ := (r _).mp run
    cases t with
    | none => exact (safe m).elim
    | some v => cases Option.some.inj e; exact ⟨v,m,rfl⟩
  · rintro ⟨y,hit,rfl⟩
    exact (sim.1 ((r _).mpr ⟨some y,hit,rfl⟩)).2

end Shift

private theorem shift (p : Loc) (xs : List Loc) (spare : p ∉ xs) :
    ∃ d : Shift p, (∀ n q, q ∈ xs → (d.s n).loc q = q) ∧
      ∀ ys : List Loc, ∀ N : Nat, ∃ n ≥ N, (d.s n).loc p ∉ ys := by
  obtain ⟨s,stay,esc,sur,lim⟩ := shifts xs p spare
  let d : Shift p :=
    { s := s
      loc := fun q => Classical.choose (lim q)
      fresh := fun q => (choose_spec (lim q)).1
      limit := fun q => (choose_spec (lim q)).2
      onto := by
        intro t ne
        obtain ⟨q,i,u⟩ := sur t ne
        obtain ⟨j,v⟩ := (choose_spec (lim q)).2
        exact ⟨q,(v (i+j) (by omega)).symm.trans (u _ (by omega))⟩ }
  exact ⟨d,stay,esc⟩

end Reserve

open Reserve in
/-- Adjoining one fresh cell preserves all tests on return values that
respect renaming outside the given support. A single policy works for
every program and every test, including absence of any given result. -/
theorem reserve_fresh (xs : List Loc) (p : Loc) (spare : p ∉ xs)
    (w : Value Loc) (a : Allocator Loc) :
    ∃ b : Allocator Loc, ∀ (k : Var → Expr Loc) (x : Row Loc),
      (∀ s : Renaming Loc, (∀ q ∈ xs, s.loc q = q) → s.onRow x = x) →
      (¬ fromInput k x a none) →
      (¬ fromInput k (attach x (Heap.cell p w)) b none) ∧
      ∀ test : Value Loc → Prop,
        (∀ s : Renaming Loc, (∀ q ∈ xs, s.loc q = q) →
          ∀ v, test (s.act v) ↔ test v) →
        ((∃ y, fromInput k (attach x (Heap.cell p w)) b (some y) ∧ test y.1) ↔
          ∃ y, fromInput k x a (some y) ∧ test y.1) := by
  obtain ⟨d,stay,_⟩ := shift p xs spare
  refine ⟨d.policy a,fun k x fixed safe => ?_⟩
  have same : d.row x = x := by
    obtain ⟨n,e⟩ := d.row_limit x
    rw [← e n (Nat.le_refl _)]
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [move_step,ih,fixed _ (stay n)]
  have h := d.with_cell a _ w (d.offers a w) k x safe
  rw [same] at h
  refine ⟨fun bad => ?_,fun test inv => ?_⟩
  · obtain ⟨_,_,z⟩ := (h none).mp bad; contradiction
  have stable (y : Row Loc) : test (d.row y).1 ↔ test y.1 := by
    obtain ⟨n,e⟩ := d.row_limit y
    rw [← e n (Nat.le_refl _)]
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [move_step]; exact (inv _ (stay n) _).trans ih
  constructor
  · rintro ⟨_,hit,t⟩
    obtain ⟨y,m,e⟩ := (h _).mp hit
    cases Option.some.inj e
    exact ⟨y,m,(stable y).mp t⟩
  · rintro ⟨y,m,t⟩
    exact ⟨_,(h _).mpr ⟨y,m,rfl⟩,(stable y).mpr t⟩

/-- Preserve the absence of *all* exits while adjoining a cell outside
a finite support of the input. This includes pointers stored in values. -/
theorem silent_with_fresh (k : Var → Expr Loc) (x : Row Loc) (xs : List Loc)
    (fixed : ∀ s : Renaming Loc, (∀ q ∈ xs, s.loc q = q) → s.onRow x = x)
    (p : Loc) (spare : p ∉ xs) (w : Value Loc)
    {a : Allocator Loc} (silent : ∀ z, ¬ fromInput k x a z) :
    ∃ b : Allocator Loc, ∀ z, ¬ fromInput k (attach x (Heap.cell p w)) b z := by
  obtain ⟨b,agree⟩ := reserve_fresh xs p spare w a
  obtain ⟨safe,test⟩ := agree k x fixed (silent none)
  refine ⟨b,?_⟩
  rintro (_|y) hit
  · exact safe hit
  obtain ⟨t,m,_⟩ := (test (fun _ => True) (fun _ _ _ => Iff.rfl)).mp ⟨y,hit,trivial⟩
  exact silent _ m

/-- A silent run at an address-independent input on the empty heap
can be repeated with a prescribed cell present. It is essential to
transport the entire policy. A finite witness for a normal output
on its own could not establish absence of all outputs. -/
theorem silent_with_cell (k : Var → Expr Loc) {i : Value Loc}
    (fixed : ∀ s : Renaming Loc, s.act i = i) (p : Loc) (w : Value Loc)
    {a : Allocator Loc} (silent : ∀ z, ¬ fromInput k (i,Heap.emp) a z) :
    ∃ b : Allocator Loc, ∀ z, ¬ fromInput k (i,Heap.cell p w) b z := by
  simpa only [attach,Heap.emp_join] using
    silent_with_fresh k (i,Heap.emp) [] (fun s _ => Prod.ext (fixed s) s.emp)
      p (by simp) w silent

open Reserve in
/-- A single reserved cell can carry arbitrary data, even when no
location was free across the original group. The maps work for every
public expression, not just for a chosen program or finite trace.
A fault can be reflected at the maximal policy. For safe runs, the
two directions match entire outcomes, including empty ones. -/
theorem reserve_cell (p : Loc) :
    ∃ pack : Value Loc → Row Loc → Row Loc,
      (∀ v x, (pack v x).2.get p = some v) ∧
      (∀ v x y, pack v x = pack v y → x = y) ∧
      (∀ (k : Var → Expr Loc) x a v, fromInput k x a none →
        fromInput k (pack v x) .allFree none) ∧
      let agree := fun (a b : Allocator Loc) v =>
        ∀ (k : Var → Expr Loc) x, ¬ fromInput k x a none → ∀ z,
          fromInput k (pack v x) b z ↔ ∃ y, fromInput k x a (some y) ∧ z = some (pack v y)
      (∀ a, ∃ b, ∀ v, agree a b v) ∧ (∀ b v, ∃ a, agree a b v) := by
  obtain ⟨d,_,esc⟩ := shift p [] (by simp)
  let pack := fun v x => attach (d.row x) (Heap.cell p v)
  refine ⟨pack,?_,?_,fun k x a v => d.lift_fault esc k v x a,?_,?_⟩
  · intro v x
    have sep : (d.row x).2.disj (Heap.cell p v) := ((Heap.emp_disj _).put (d.clear x.2) _).symm
    change ((d.row x).2.join (Heap.cell p v)).get p = _
    rw [Heap.join_comm sep]
    exact Heap.join_owned (Heap.get_cell ..)
  · intro v x y eq
    have undo (z : Row Loc) : (pack v z).2.put p none = (d.row z).2 := by
      have c := d.clear z.2
      have sep := (Heap.emp_disj _).put c (some v)
      change ((d.heap z.2).join (Heap.cell p v)).put p none = d.heap z.2
      rw [Heap.cell,Heap.join_comm sep.symm,Heap.put_join c,Heap.put_put,
        Heap.put_same (Heap.get_emp p),Heap.emp_join]
    apply d.row_inj
    have fst := congrArg Prod.fst eq
    exact Prod.ext fst (by rw [← undo,← undo,eq])
  · exact fun a => ⟨d.policy a,fun v => d.with_cell a _ v (d.offers a v)⟩
  · intro b v
    obtain ⟨a,h⟩ := d.recover b v
    exact ⟨a,d.with_cell a b v h⟩

end
end CSL.HeapLang
