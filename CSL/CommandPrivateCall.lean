import CSL.CommandPrivateFrame
import CSL.CommandResourceFrame

/-! A real allocation before the call. One address can be used
for all inputs, with the entire address space of the service moved
out of the way. Private cells are reflected even in faulty runs. -/
namespace CSL.Cmd
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {n : Nat} {lib : (Fin n → Loc) → Cmd Loc}
  {P Q : HCtx Loc} {xs : List Loc} {d t : Loc} {f : Heap Loc}
  {s j : Embedding Loc}

/-- Every address initially reachable through a moved port
belongs to the range of the injection. -/
theorem Embedding.reachable (s : Embedding Loc) (ι : Fin n → Loc)
    {h : Heap Loc} {p : Loc} (m : Reachable (s.loc ∘ ι) (s.heap h) p) :
    ∃ x, p = s.loc x := by
  induction m with
  | port i => exact ⟨ι i,rfl⟩
  | load prev data ih =>
    obtain ⟨x,rfl⟩ := ih
    rw [s.get] at data
    obtain ⟨v,_,eq⟩ := Option.map_eq_some_iff.mp data
    cases v <;> cases eq
    exact ⟨_,rfl⟩

private theorem replay_call (src : Source lib) (ι : Fin n → Loc) (old w : Value Loc)
    (dt : d ≠ t) (wire : s.loc ∘ ι = ι) (same : j.loc = s.loc)
    (off : ∀ x, f.get (s.loc x) = none) (cut : ∀ h, (s.heap h).disj f)
    (place : ∀ h, j.heap h = (s.heap h).join f)
    (layout : f = (Heap.cell t w).join (Heap.cell d (.loc t))) :
    ∀ h a, ∃ b, ∀ z,
      (alloc (val (.loc d)) (val w) ;; lib ι) ((s.heap h).join (Heap.cell d old)) b z ↔
        ∃ o, lib ι h a o ∧ z = o.map j.heap := by
  intro h a
  have shield (p) (m : Reachable ι (s.heap h) p) : f.get p = none := by
    rw [← wire] at m
    obtain ⟨x,rfl⟩ := s.reachable ι m
    exact off x
  have space := cut h
  rw [layout,Heap.disj_join,beside_cell,beside_cell] at space
  obtain ⟨b,openCell,agree⟩ := open_preserving space.2 space.1 dt old w (j.policy a)
  rw [← layout] at agree openCell
  have step : lib ι ((s.heap h).join f) b = lib ι (j.heap h) (j.policy a) := by
    rw [place,(src.frame_all b (cut h) shield).2,agree,(src.frame_all _ (cut h) shield).2]
  refine ⟨b,fun z => ?_⟩
  rw [seq_single _ openCell,step]
  have e := src.embed j ι h a z
  rwa [same,wire] at e


/-- Disposing of the workspace returns the local heap unchanged
beside the reset root. Stored pointers need not be live. -/
private theorem close_at {h : Heap Loc} {w : Value Loc} (dt : d ≠ t)
    (area : f = (Heap.cell t w).join (Heap.cell d (.loc t))) (cut : h.disj f)
    (reset : Value Loc) (a : Allocator Loc) (z) :
    let x := Value.loc d
    [cmd| free(*x) ;; *x := reset] (h.join f) a z ↔
      z = some (h.join (Heap.cell d reset)) := by
  intro x
  let A := fun g => g = h
  have call := close_frame x reset (Upper (Atom A))
  rw [resource_upper_atom,resource_upper_atom,hsep_comm A (pt x reset)] at call
  have ok : hsep (pt x reset) A (h.join (Heap.cell d reset)) := by
    have sep := cut
    rw [area,Heap.disj_join,beside_cell,beside_cell] at sep
    have inPlace := (beside_cell h d reset).mpr sep.2
    exact ⟨_,_,inPlace.symm,Heap.join_comm inPlace,by simp [x],rfl⟩
  have frameData : ∃ t, hsep (pt x (.loc t)) (fun g => ∃ v, pt (.loc t) v g) f :=
    ⟨t,_,_,cell_disjoint dt (.loc t) w,area.trans (Heap.join_comm
      (cell_disjoint dt.symm _ _)),by simp [x],w,by simp⟩
  obtain ⟨u,o,b⟩ := call.test a (h.join f) (upper_atom.mpr (by
    rintro _ rfl
    exact ⟨_,_,cut,rfl,rfl,frameData⟩))
  have unique : ∀ ⦃l g⦄, A l → A g → l = g := fun _ _ l k => l.trans k.symm
  have one := cell_unique x reset unique
  cases z with
  | none => simp [o.safe]
  | some g =>
    rw [o.mem,Option.some.injEq]
    exact ⟨fun i => one (upper_atom.mp b i) ok,by rintro rfl; exact (upper_unique one b _).mpr ok⟩

/-- A deterministic cleanup can be appended to a complete match.
In particular it cannot turn an empty outcome into a return. -/
private theorem finish_call {c k l : Cmd Loc} {a b : Allocator Loc} {h g : Heap Loc}
    {start stop : Heap Loc → Heap Loc}
    (replay : ∀ z, c h b z ↔ ∃ o, k g a o ∧ z = o.map start)
    (release : ∀ y z, l (start y) b z ↔ z = some (stop y)) :
    ∀ z, (c ;; l) h b z ↔ ∃ o, k g a o ∧ z = o.map stop := by
  intro z
  rw [seq,extend_apply,Outcome.bind_mem]
  constructor
  · rintro (⟨rfl,i⟩|⟨u,i,j⟩)
    · obtain ⟨(_|x),m,e⟩ := (replay _).mp i
      · exact ⟨_,m,rfl⟩
      cases e
    · obtain ⟨(_|x),m,e⟩ := (replay _).mp i
      · cases e
      cases Option.some.inj e
      exact ⟨_,m,(release _ _).mp j⟩
  · rintro ⟨(_|x),m,rfl⟩
    · exact .inl ⟨rfl,(replay _).mpr ⟨_,m,rfl⟩⟩
    exact .inr ⟨_,(replay _).mpr ⟨_,m,rfl⟩,(release x _).mpr rfl⟩


theorem scratch_source {w reset : Value Loc} (src : Source lib) (i : Fin n)
    (first : Literal w) (last : Literal reset) :
    Source (fun ι => let x := Value.loc (ι i)
      [cmd| *x := alloc(w) ;; {lib ι} ;; free(*x) ;; *x := reset]) :=
  .seq (.alloc (.port i) (.lit first))
    (.seq src (.seq (.free (.load (.port i))) (.store (.port i) (.lit last))))

/-- Test with a real allocation and cleanup, with one fixed root,
entry content, initialization and reset. The tested library may
allocate itself, return pointers, or make only collective progress.
The source condition on its wiring is used for the reverse direction. -/
theorem Source.scratch_iff (src : Source lib) (ι : Fin n → Loc)
    (ports : ∀ i, ι i ∈ xs) (away : d ∉ xs)
    (move : ∀ s : Embedding Loc, s.heap Heap.emp = Heap.emp →
      (∀ p ∈ xs, s.loc p = p) →
      (∀ u, P u → P (u.image s.heap)) ∧ (∀ u, Q (u.image s.heap) → Q u))
    (old w reset : Value Loc) :
    let x := Value.loc d
    Triple (Resource (pt x old) P)
        [cmd| *x := alloc(w) ;; {lib ι} ;; free(*x) ;; *x := reset]
        (Resource (pt x reset) Q) ↔ Triple P (lib ι) Q := by
  intro x
  constructor
  · intro test
    obtain ⟨t,fresh⟩ := InfiniteLoc.fresh (d :: xs)
    simp only [List.mem_cons,not_or] at fresh
    have dt : d ≠ t := Ne.symm fresh.1
    let f := (Heap.cell t w).join (Heap.cell d (.loc t))
    have free (p) (m : p ∈ xs) : f.get p = none :=
      (Heap.join_none ..).mpr ⟨Heap.get_other _ _ (fun e => fresh.2 (e ▸ m)),
        Heap.get_other _ _ (fun e => away (e ▸ m))⟩
    obtain ⟨s,j,fix,empty,off,same,cut,place⟩ := Embedding.reserve f free
    obtain ⟨enter,back⟩ := move s empty fix
    have wire : s.loc ∘ ι = ι := funext fun i => fix _ (ports i)
    have root (v : Value Loc) (h : Heap Loc) : (s.heap h).disj (Heap.cell d v) := by
      have room := cut h
      unfold f at room
      rw [Heap.disj_join,beside_cell,beside_cell] at room
      exact (beside_cell ..).mpr room.2
    rw [← seq_assoc] at test
    apply Triple.pull_image test (fun h => (s.heap h).join (Heap.cell d old))
      (fun h => (s.heap h).join (Heap.cell d reset))
    · intro u m
      exact add_resource (by simp [x]) (root old) (enter u m)
    · intro u m
      apply back
      apply strip_resource (root reset) _ m
      intro h l g left right cell e
      rw [pt_loc] at cell
      subst g
      exact (cancel_cell left right e).1
    · intro h a
      obtain ⟨b,call⟩ := replay_call src ι old w dt wire same off cut place rfl h a
      refine ⟨b,finish_call call ?_⟩
      intro g z
      rw [place]
      exact close_at dt rfl (cut g) reset b z
  · intro call
    apply (allocate_frame x old w P (.val _) (fun _ _ => rfl)).bind
    apply (frame call (src.program ι) _).bind
    apply (close_frame x reset Q).strengthen
    apply resource_left
    rintro _ ⟨u,g,h,cut,e,m,i⟩
    exact ⟨u,g,h,cut,e,m,w,i⟩

end
end CSL.Cmd
