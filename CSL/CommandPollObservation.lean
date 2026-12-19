import CSL.CommandPollReflection
import CSL.CommandPollLibrary

/-! Reading the client backwards. The library cannot name the ledger
or invoice. We test it in a placement which carries both cells, then
reflect the actual guard and the resources required by cleanup. -/
namespace CSL.Cmd.Poll
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {h : Heap Loc} {pay : Cmd Loc}
  {v k : Int} {s : Embedding Loc} {ι : Fin 2 → Loc} {a r : Loc}

private theorem invoice_part (ne : a ≠ r) (bill : h.get a = some (.int v))
    (ledger : h.get r = some (.int k)) :
    hsep (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))) (fun _ => True) h := by
  rw [hsep_assoc]
  refine (cell_split a).mpr ⟨h.put a none,Heap.get_put ..,?_,?_⟩
  · have g := (Heap.get_other h none ne.symm).trans ledger
    exact (cell_split r).mpr ⟨_,Heap.get_put (h.put a none) r none,trivial,by
      rw [Heap.put_put,Heap.put_same g]⟩
  · rw [Heap.put_put,Heap.put_same bill]

private theorem classify (wire : s.loc ∘ ι = ι)
    (model : hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k)) (s.heap Heap.emp))
    (keep : ∀ h p x, (s.heap Heap.emp).get p = some x → (s.heap h).get p = some x)
    (ne : a ≠ r) (L : Nat) (α : Allocator Loc) (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))))) pay
      (Upper (Atom (pt (.loc r) (.int (k+v)))))) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    let tail := finish q d L pay (free (val (.loc a)))
    ¬ tail (s.heap h) α none →
    (∀ u, tail (s.heap h) α (some u) → ∃ w, pt (.loc r) w u) →
    ∃ b : Bool, selected q d L b h ∧
      ∀ u, tail (s.heap h) α (some u) → pt (.loc r) (.int (if b then k+v else k)) u := by
  intro q d tail safe done
  have bill : (s.heap Heap.emp).get a = some (.int v) := load_cell model
  have ledger : (s.heap Heap.emp).get r = some (.int k) := by
    rw [hsep_comm] at model
    exact load_cell model
  have held := invoice_part ne (keep h _ _ bill) (keep h _ _ ledger)
  obtain ⟨b,test,cells,out⟩ := recover_finish (q := ι 0) (d := ι 1) (a := α) L
    prog spec held safe done
  exact ⟨b,pull_selected wire (fun _ m => cell_unique _ _ (pt_unique _ _) m model)
    L b cells test,out⟩

/-- Only the two upper contributions require a pointwise proof here.
The implication to a triple holds because each supplies a witness and
the upper bound is stable under union. -/
private theorem two_decisions {F : HProp Loc} {D : Bool → HProp Loc} {c : Cmd Loc}
    (run : ∀ f, F f → ∀ a, (¬ c f a none) ∧
      (∀ g, c f a (some g) → ∃ b, D b g) ∧
      ∀ b, ∃ g, c f a (some g) ∧ D b g) :
    Triple (Atom F) c (Plus (Upper (Atom (D true))) (Upper (Atom (D false)))) := by
  have cover : Triple (Upper (Atom F)) c (Upper (Atom (fun g => D true g ∨ D false g))) := by
    apply each
    intro f m a
    obtain ⟨ok,bound,live⟩ := run f m a
    obtain ⟨g,t,_⟩ := live true
    refine ⟨ok,⟨g,t⟩,?_⟩
    intro h o
    obtain ⟨(_|_),j⟩ := bound h o
    · exact .inr j
    · exact .inl j
  rintro X ⟨r,m,x⟩
  obtain ⟨u,out,z⟩ := cover.run m ⟨r,Group.incl_refl _,x⟩
  obtain ⟨f,t⟩ := r.live
  obtain ⟨a,j⟩ := origin m t
  have lower (b) : Lower (Upper (Atom (D b))) u := by
    obtain ⟨g,k,n⟩ := (run f ((x f).mp t) a).2.2 b
    exact lower_upper_atom.mpr ⟨g,(exit_iff out g).mpr ⟨a,f,j,k⟩,n⟩
  exact ⟨u,out,plus_upper_iff.mpr ⟨z,lower true,lower false⟩⟩


/-- Test the whole client at the placements of the actual two-cell
executions. No assumption on the polling result is used. -/
private theorem recover_poll {lib : (Fin 2 → Loc) → Cmd Loc}
    (src : Source lib) (wire : s.loc ∘ ι = ι)
    (model : hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k)) (s.heap Heap.emp))
    (keep : ∀ h p x, (s.heap Heap.emp).get p = some x → (s.heap h).get p = some x)
    (ne : a ≠ r) (nz : v ≠ 0) (L : Nat) (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))))) pay
      (Upper (Atom (pt (.loc r) (.int (k+v)))))) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    (∀ f, record q d 0 .unit f → ready q d (.loc a) (.loc r) v k (s.heap f)) →
    Triple (Upper (Atom (ready q d (.loc a) (.loc r) v k)))
      (collect q d (.loc a) L (lib ι) pay)
      (Plus (Atom (pt (.loc r) (.int (k+v)))) (Atom (pt (.loc r) (.int k)))) →
    Triple (Atom (record q d 0 .unit)) (lib ι)
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) := by
  intro q d start client
  let tail := finish q d L pay (free (val (.loc a)))
  apply two_decisions (D := selected q d L)
  intro f input α
  let β := s.policy α
  obtain ⟨u,out,post⟩ := client.test β (s.heap f)
    (upper_atom.mpr (by rintro _ rfl; exact start _ input))
  obtain ⟨x,y,rfl,charged,declined⟩ := plus_iff.mp post
  have move := src.embed s ι f α
  rw [wire] at move
  have step (g) (m : lib ι f α (some g)) :
      ∃ b : Bool, selected q d L b g ∧
        ∀ z, tail (s.heap g) β (some z) → pt (.loc r) (.int (if b then k+v else k)) z := by
    have actual := (move _).mpr ⟨_,m,rfl⟩
    apply classify wire model keep ne L β prog spec
    · intro bad
      exact out.safe (.inr ⟨_,actual,bad⟩)
    · intro z o
      rcases (out.mem _).mp (.inr ⟨_,actual,o⟩) with j|j
      · exact ⟨_,(charged _).mp j⟩
      · exact ⟨_,(declined _).mp j⟩
  refine ⟨fun bad => out.safe (.inl ⟨rfl,(move none).mpr ⟨none,bad,rfl⟩⟩),?_,?_⟩
  · intro g m
    obtain ⟨b,t,_⟩ := step g m
    exact ⟨b,t⟩
  · intro b
    have reach : ∃ z, (x.union y).has z ∧ pt (.loc r) (.int (if b then k+v else k)) z := by
      cases b
      · obtain ⟨z,j⟩ := y.live
        exact ⟨z,.inr j,(declined _).mp j⟩
      · obtain ⟨z,j⟩ := x.live
        exact ⟨z,.inl j,(charged _).mp j⟩
    obtain ⟨z,j,kz⟩ := reach
    obtain ⟨p,t,o⟩ := seq_normal.mp ((out.mem _).mpr j)
    obtain ⟨(_|g),m,e⟩ := (move _).mp t
    · cases e
    cases Option.some.inj e
    obtain ⟨b',sel,endAt⟩ := step g m
    have eq := (load_one kz).symm.trans (load_one (endAt z o))
    have same : b = b' := by
      cases b <;> cases b' <;> simp at eq ⊢ <;> omega
    exact ⟨g,m,same.symm ▸ sel⟩


/-- The exact requirement for this client, for any conforming credit
implementation. Neither the prefix format nor a separate safety or
progress premise on the polling library is assumed. -/
theorem selected_iff {lib : (Fin 2 → Loc) → Cmd Loc} (src : Source lib)
    (ι : Fin 2 → Loc) (a r : Loc) (distinct : [a,r,ι 0,ι 1].Nodup)
    (L : Nat) (v k : Int) (nz : v ≠ 0) (prog : Program pay)
    (spec : Triple (Upper (Atom (hsep (pt (.loc a) (.int v)) (pt (.loc r) (.int k))))) pay
      (Upper (Atom (pt (.loc r) (.int (k+v)))))) :
    let q := Value.loc (ι 0)
    let d := Value.loc (ι 1)
    Triple (Upper (Atom (ready q d (.loc a) (.loc r) v k)))
      (collect q d (.loc a) L (lib ι) pay)
      (Plus (Atom (pt (.loc r) (.int (k+v)))) (Atom (pt (.loc r) (.int k)))) ↔
    Triple (Atom (record q d 0 .unit)) (lib ι)
      (Plus (Upper (Atom (selected q d L true))) (Upper (Atom (selected q d L false)))) := by
  intro q d
  refine ⟨?_,payment_selected _ _ _ _ _ _ _ prog spec (src.program ι)⟩
  obtain ⟨f,model,clear,ports,ne⟩ := invoice_frame ι a r v k distinct
  obtain ⟨s,fix,place,keep⟩ := Embedding.beside _ f clear
  have empty : s.heap Heap.emp = f := by
    rw [place,Heap.emp_join]
    intro p u t
    simp at t
  have wire : s.loc ∘ ι = ι := funext fun i => fix _ (ports i)
  refine recover_poll src wire (by rw [empty]; exact model) (by rw [empty]; exact keep)
    ne nz L prog spec ?_
  intro h m
  have named := record_within _ _ 0 .unit m
  have sep := named.disjoint clear
  exact ⟨f,h,sep.symm,(place _ named).trans (Heap.join_comm sep),model,m⟩

end
end CSL.Cmd.Poll
