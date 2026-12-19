import CSL.CommandRouting
import CSL.CommandDecisionTest
import CSL.CommandDecisionCases

/-! A routing cell initially chooses which audit to run. Its contents
can be destroyed when opening the workspace. Both providers must see
the same review group. There is no common-policy assumption. -/
namespace CSL.Cmd.Settlement
noncomputable section
variable {Loc : Type} [InfiniteLoc Loc] {q r d : Loc} {n : Nat}
  {P : HCtx Loc} {lib : Bool → (Fin n → Loc) → Cmd Loc}

theorem audit_router_source (src : ∀ m, Source (lib m))
    (wire : Bool → Fin n → Fin 3) :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      reportBy z (fun m => auditedLog x y z (lib m (ι ∘ wire m)))) :=
  reportBy_source 2 (lib := fun m ι =>
    auditedLog (.loc (ι 0)) (.loc (ι 1)) (.loc (ι 2)) (lib m (ι ∘ wire m)))
    fun m => auditedLog_source (src m) (wire m)

/-- Each standalone service must produce both decision classes.
Within each of the four reports, any retry requires a success.
The converse needs an installable private workspace for each request. -/
theorem audit_router_iff (qr : q ≠ r) (src : ∀ m, Source (lib m))
    (ι : Bool → Fin n → Loc)
    (room : ∀ m, P ⊢ᶜ Upper (Atom (fun h =>
      ∃ xs, q ∈ xs ∧ r ∈ xs ∧ (∀ i, ι m i ∈ xs) ∧ d ∉ xs ∧ within xs h))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let service := fun m => auditedLog x y z (lib m (ι m))
    let out := fun m b => Resource (pt z (.pair (.bool m) (.bool b))) (recorded x)
    Triple (Sep P (Atom (fun f => ∃ m, pt z (.bool m) f))) (reportBy z service)
      (SumOf fun m => Plus (out m true) (out m false)) ↔
      ∀ m, Triple P (lib m (ι m))
        (Plus (Upper (Atom (fun h => ∃ w, hsep (pt x (.bool true)) (pt y w) h)))
          (Upper (Atom (pt x (.bool false))))) := by
  intro x y z service out
  refine (reportBy_iff service d P (fun _ _ => recorded x)).trans ?_
  exact forall_congr' fun m => audited_iff qr (src m) (ι m) (room m) (.bool m)

/-- Three requests, including one pending request, on both routes.
Construct the product itself to rule out a vacuous acceptance test. -/
theorem route_ready (qr : q ≠ r) (qd : q ≠ d) (rd : r ≠ d) (k : Int) :
    ∃ s, Sep (reviews (.loc q) (.loc r) k) (Atom (fun f => ∃ m, pt (.loc d) (.bool m) f)) s := by
  obtain ⟨_,s,p,_,give⟩ := review_group qr qd rd k
  have free (h) (m : s.has h) : h.get d = none := by
    obtain ⟨f,cut,t,_⟩ := give _ m
    rw [pt_loc] at t
    subst f
    exact (beside_cell ..).mp cut
  exact ⟨_,(selector_suite d Value.bool p free).2⟩

/-- Each of the two approved implementations can be used on each
route. Neither is run on behalf of the other. -/
theorem routed_review (q r d : Loc) (k : Int) {checks : Bool → Cmd Loc}
    (made : ∀ m, Program (checks m))
    (ok : ∀ m, Triple (reviews (.loc q) (.loc r) k) (checks m)
      (Plus (Atom (decision (.loc q) (.loc r) k true))
        (Atom (decision (.loc q) (.loc r) k false)))) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let service := fun m => auditedLog x y z (checks m)
    let out := fun m b => Resource (pt z (.pair (.bool m) (.bool b))) (recorded x)
    Triple (Sep (reviews x y k) (Atom (fun f => ∃ m, pt z (.bool m) f))) (reportBy z service)
      (SumOf fun m => Plus (out m true) (out m false)) := by
  intro x y z service out
  apply (reportBy_iff service d _ (fun _ _ => recorded x)).mpr
  exact fun m => audit_review d _ (made m) (ok m)

theorem two_reviews (q r d : Loc) (k : Int) :
    let x := Value.loc q
    let y := Value.loc r
    let z := Value.loc d
    let service := fun m => auditedLog x y z (cond m (review x) (stagedReview x))
    let out := fun m b => Resource (pt z (.pair (.bool m) (.bool b))) (recorded x)
    Triple (Sep (reviews x y k) (Atom (fun f => ∃ m, pt z (.bool m) f))) (reportBy z service)
      (SumOf fun m => Plus (out m true) (out m false)) := by
  intro x y z service out
  apply routed_review q r d k (checks := fun m => cond m (review x) (stagedReview x))
  · intro m
    cases m
    · exact stagedReview_source.program (fun _ => q)
    · exact review_source.program (fun _ => q)
  · intro m
    cases m
    · exact stagedReview_spec q y k
    · exact review_spec x y k

theorem two_reviews_source :
    Source (fun ι : Fin 3 → Loc =>
      let x := Value.loc (ι 0)
      let y := Value.loc (ι 1)
      let z := Value.loc (ι 2)
      reportBy z (fun m => auditedLog x y z (cond m (review x) (stagedReview x)))) := by
  apply audit_router_source (n := 1)
    (lib := fun m ι => cond m (review (.loc (ι 0))) (stagedReview (.loc (ι 0))))
    _ (fun _ _ => 0)
  intro m
  cases m
  · exact stagedReview_source
  · exact review_source


/-- After erasure the pooled log still has a success for each
decision class where a retry occurs. Erasure by itself does not
give this result for arbitrary assertions on each provider. -/
theorem deliver_report {clients : Bool → Cmd Loc}
    (test : Triple P (reportBy (.loc d) clients) (SumOf fun m =>
      Plus (Resource (pt (.loc d) (.pair (.bool m) (.bool true))) (recorded (.loc q)))
        (Resource (pt (.loc d) (.pair (.bool m) (.bool false))) (recorded (.loc q))))) :
    let x := Value.loc q
    let z := Value.loc d
    Triple P [cmd| if: *z then {clients true} else {clients false}]
      (Plus (Resource (pt z (.bool true)) (recorded x))
        (Resource (pt z (.bool false)) (recorded x))) := by
  intro x z
  let L := fun b => Resource (pt z (.bool b)) (recorded x)
  have merge (b) : Fusion (L b) ⊢ᶜ L b := by
    unfold L
    rw [← resource_fusion]
    exact resource_mono (recorded_fusion x)
  have write := Triple.sumOf (fun m =>
    (drop_at d m true (recorded x)).plus (drop_at d m false (recorded x)))
  apply ((test.bind write).congr (k := [cmd| if: *z then {clients true} else {clients false}])
    (fun _ p _ i => reportBy_erase clients test p i)).weaken
  rintro _ ⟨u,rfl,t⟩
  have pair (m : Bool) : ∃ w : Group (Heap Loc) × Group (Heap Loc),
      u m = w.1.union w.2 ∧ L true w.1 ∧ L false w.2 := by
    obtain ⟨a,b,e,i,j⟩ := plus_iff.mp (t m)
    exact ⟨(a,b),e,i,j⟩
  obtain ⟨w,v⟩ := Classical.axiomOfChoice pair
  refine plus_iff.mpr ⟨Group.merge (fun m => (w m).1),Group.merge (fun m => (w m).2),
    Group.ext ?_,merge true ⟨Bool,inferInstance,_,rfl,fun m => (v m).2.1⟩,
    merge false ⟨Bool,inferInstance,_,rfl,fun m => (v m).2.2⟩⟩
  intro h
  constructor
  · rintro ⟨m,i⟩
    rw [(v m).1] at i
    exact i.imp (fun k => ⟨m,k⟩) (fun k => ⟨m,k⟩)
  · rintro (⟨m,k⟩|⟨m,k⟩)
    · exact ⟨m,by rw [(v m).1]; exact .inl k⟩
    · exact ⟨m,by rw [(v m).1]; exact .inr k⟩

end
end CSL.Cmd.Settlement
