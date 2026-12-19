import CSL.CommandVoucherPay

/-! Source-level wiring and boundary checks for the voucher client. -/
namespace CSL.Cmd.Vouchers
noncomputable section
open Settlement
variable {Loc : Type} [InfiniteLoc Loc]

theorem live (t p a q r : Loc) (n : Nat) (v k : Int) (distinct : [t,p,a,q,r].Nodup) :
    ∃ u, Atom (hsep (pt (.loc t) .unit)
      (hsep (pt (.loc p) (.int n)) (till (.loc a) (.loc q) (.loc r) v k))) u := by
  suffices ∃ h, hsep (pt (.loc t) .unit)
      (hsep (pt (.loc p) (.int n)) (till (.loc a) (.loc q) (.loc r) v k)) h from
    ⟨⟨_,this⟩,fun _ => Iff.rfl⟩
  simp only [till,decision,↓reduceIte]
  have last : pt (.loc r) (.int k) (Heap.cell r (.int k)) := ⟨_,rfl,rfl⟩
  refine ⟨_,cell_intro ?_ (cell_intro ?_ (cell_intro ?_ (cell_intro ?_ last)))⟩
  all_goals
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      or_false,not_or,List.nodup_nil,and_true] at distinct
    simp_all [Heap.cell,Heap.put]

theorem counter_ports :
    Source (fun ι : Fin 3 → Loc =>
      let p := Value.loc (ι 0)
      let a := Value.loc (ι 1)
      let r := Value.loc (ι 2)
      counter p [cmd| *r := *r + *a]) := by
  apply counter_source (work := fun ι : Fin 3 → Loc =>
    let a := Value.loc (ι 1)
    let r := Value.loc (ι 2)
    [cmd| *r := *r + *a]) _ 0
  cmd_source

/-- A single binary library linked into two loops. No heap address
beyond the five caller-supplied entries is named by this command. -/
theorem linked {lib : (Fin 2 → Loc) → Cmd Loc}
    (src : Source lib)
    (contract : ∀ θ v, Triple (Atom (request (.loc (θ 0)) (.loc (θ 1)) v)) (lib θ)
      (Upper (Atom (ticket (.loc (θ 0)) (.loc (θ 1)) v)))) :
    let w : Fin 2 → Fin 5 := fun i => if i = 0 then 1 else 2
    let client := fun ι : Fin 5 → Loc =>
      materialize (.loc (ι 0)) (.loc (ι 1))
        (settle (.loc (ι 1)) (.loc (ι 3)) (.loc (ι 4)) (lib (ι ∘ w)))
    Source client ∧ ∀ ι (n : Nat) (v k : Int) R,
      let head := Value.loc (ι 0)
      let p := Value.loc (ι 1)
      let a := Value.loc (ι 2)
      let q := Value.loc (ι 3)
      let r := Value.loc (ι 4)
      Triple (Sep (Atom (hsep (pt head .unit) (hsep (pt p (.int n)) (till a q r v k)))) R)
        (client ι) (Sep (SumOf fun j : Fin (n+1) => Atom
          (hsep (pt head .unit) (hsep (pt p .unit) (till a q r v (k+j.val*v))))) R) := by
  intro w client
  have action := (Settlement.link src contract w 3 4).1
  have made : Source client := materialize_source action 0 1
  refine ⟨made,?_⟩
  intro ι n v k R head p a q r
  exact independent ((paid head p a q r v k n (src.program (ι ∘ w)) (contract (ι ∘ w) v)).strengthen
    (fun u m => ⟨u,Group.incl_refl u,m⟩)) (made.program ι) (tight_sumOf_atom _) R

/-- The library may even choose its preparation strategy afresh on
every redemption. The caller gets no guarantee about which pointer. -/
theorem prepare :
    let lib := fun θ : Fin 2 → Loc =>
      let p := Value.loc (θ 0)
      let a := Value.loc (θ 1)
      [cmd| choose((*p := alloc(*a)),(*p := *a ;; *p := alloc(*p)))]
    Source lib ∧ ∀ θ v, Triple (Atom (request (.loc (θ 0)) (.loc (θ 1)) v)) (lib θ)
      (Upper (Atom (ticket (.loc (θ 0)) (.loc (θ 1)) v))) := by
  intro lib
  refine ⟨direct_source.either staged_source,?_⟩
  intro θ v
  apply ((direct _ _ v).either (staged _ _ v)).weaken
  intro u z
  obtain ⟨_,_,rfl,l,r⟩ := plus_iff.mp z
  apply upper_atom.mpr
  rintro h (y|y)
  · exact upper_atom.mp l y
  · exact upper_atom.mp r y


/-- A test for a nonempty head does not certify a chain. If the first
voucher links to itself, a legal skip after the first removal leaves
the head dangling. The next iteration faults for every allocator,
irrespective of what the payment branch would have done. -/
theorem cycle_fault {t p x : Loc} (tp : t ≠ p) (tx : t ≠ x) (px : p ≠ x)
    {h : Heap Loc} (root : h.get t = some (.loc x)) (scratch : h.get p = some .unit)
    (cycle : h.get x = some (.loc x)) (act : Cmd Loc) (a : Allocator Loc) :
    drain (.loc t) (.loc p) act h a none := by
  let remove := pop (.loc t) (.loc p)
  have step (g : Heap Loc) (link : g.get t = some (.loc x)) :
      drain (.loc t) (.loc p) act g a none ↔
        remove g a none ∨ ∃ w, remove g a (some w) ∧
          (either act Cmd.skip ;; drain (.loc t) (.loc p) act) w a none := by
    have test : [operand| (*#(Value.loc t) == #()) == #false] g = some (.bool true) := by
      simp [equal,val,load,link]
    conv => lhs; rw [drain,loop_unfold,branch,test,seq_assoc]
    change (remove ;; (either act Cmd.skip ;; drain (.loc t) (.loc p) act)) g a none ↔ _
    rw [seq_fault]
  let g := (((h.put p (some (.loc x))).put t (some (.loc x))).put x none).put p (some .unit)
  have first : remove h a (some g) := by
    simp [remove,pop,seq_normal,store,free,slot,load,val,scratch,root,cycle,
      Heap.get_other _ _ tp,Heap.get_other _ _ (Ne.symm px),Heap.get_other _ _ (Ne.symm tx),
      Heap.get_other _ _ (Ne.symm tp),Heap.get_other _ _ px,g]
  have next : g.get t = some (.loc x) := by
    simp only [g,Heap.get_other _ _ tp,Heap.get_other _ _ tx,Heap.get_put]
  have stale : g.get x = none := by
    simp only [g,Heap.get_other _ _ (Ne.symm px),Heap.get_put]
  refine (step h root).mpr (.inr ⟨g,first,seq_fault.mpr (.inr
    ⟨g,(either_eval ..).mpr (.inr rfl),(step g next).mpr (.inl ?_)⟩)⟩)
  have ready : g.get p = some .unit := Heap.get_put ..
  simp [remove,pop,seq_fault,store,slot,load,val,ready,next,stale,
    Heap.get_other _ _ tp,Heap.get_other _ _ (Ne.symm px)]

end
end CSL.Cmd.Vouchers
