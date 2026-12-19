import CSL.CommandCells
import CSL.CommandFrame
import CSL.Witness

/-! The same comparison after two orders of framing and choice.
The common witness is the group of values in the input cell q. -/
namespace CSL.Cmd
noncomputable section
open Classical
variable {Loc : Type} [InfiniteLoc Loc] {F G : HProp Loc}

/-- The two contributions fix their union even when they overlap. -/
theorem tight_plus : Tight (Plus (Atom F) (Atom G)) := by
  intro a b x y _
  obtain ⟨u,v,rfl,m,n⟩ := plus_iff.mp x
  obtain ⟨s,t,rfl,g,h⟩ := plus_iff.mp y
  exact Group.ext (fun z => or_congr ((m z).trans (g z).symm) ((n z).trans (h z).symm))

/-- Fix the actual background before splitting a choice. No uniqueness
property of R and no tightness of either local postcondition is needed. -/
theorem either_independent {P R A B : HCtx Loc} {c k : Cmd Loc}
    (left : ∀ T, R T → Triple (Sep P (· = T)) c (Sep A (· = T)))
    (right : ∀ T, R T → Triple (Sep P (· = T)) k (Sep B (· = T))) :
    Triple (Sep P R) (either c k) (Sep (Plus A B) R) := by
  rintro X ⟨r,h,s,T,p,m,d,e⟩
  obtain ⟨u,v,w⟩ := ((left T m).either (right T m)).run h ⟨s,T,p,rfl,d,e⟩
  obtain ⟨l,t,rfl,⟨a,T₁,qa,e₁,da,ea⟩,⟨b,T₂,qb,e₂,db,eb⟩⟩ := plus_iff.mp w
  subst T₁ T₂
  refine ⟨_,v,a.union b,T,plus_iff.mpr ⟨a,b,rfl,qa,qb⟩,m,?_,?_⟩
  · rintro g (ga|gb)
    · exact da g ga
    · exact db g gb
  · intro g
    change l.has g ∨ t.has g ↔ _
    rw [ea,eb]
    constructor
    · rintro (⟨x,y,j,k,f,i⟩|⟨x,y,j,k,f,i⟩)
      · exact ⟨x,y,j,k,.inl f,i⟩
      · exact ⟨x,y,j,k,.inr f,i⟩
    · rintro ⟨x,y,j,k,(f|f),i⟩
      · exact .inl ⟨x,y,j,k,f,i⟩
      · exact .inr ⟨x,y,j,k,f,i⟩

variable (p q r : Value Loc)

private theorem put_number (x : Value Loc) (n : Int) :
    Triple (Atom (pt p x)) (store (val p) (val (.int n))) (Atom (pt p (.int n))) := by
  have t := assign emp p x (.int n) (e := val (.int n)) (by intros; rfl)
  simpa only [hsep_emp] using t

/-- Frame once. Both alternatives have to be available at the same
background group. The frame can still describe many possible groups. -/
theorem choose_framed (x : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Atom (pt p x)) R) [cmd| choose(*p := 0, *p := 1)]
      (Sep (Plus (Atom (pt p (.int 0))) (Atom (pt p (.int 1)))) R) :=
  independent ((put_number p x 0).either (put_number p x 1))
    (.either (.store (.val _) (.val _)) (.store (.val _) (.val _))) tight_plus R

/-- A branch-by-branch proof with the same conclusion as choose_framed. -/
theorem choose_framed_by_cases (x : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Atom (pt p x)) R) [cmd| choose(*p := 0, *p := 1)]
      (Sep (Plus (Atom (pt p (.int 0))) (Atom (pt p (.int 1)))) R) :=
  either_independent
    (fun _ _ => independent (put_number p x 0) (.store (.val _) (.val _)) (tight_atom _) _)
    (fun _ _ => independent (put_number p x 1) (.store (.val _) (.val _)) (tight_atom _) _)

/-- Framing each alternative is valid, but the same name R can have
two distinct witnesses in the output. -/
theorem framed_choices (x : Value Loc) (R : HCtx Loc) :
    Triple (Sep (Atom (pt p x)) R) [cmd| choose(*p := 0, *p := 1)]
      (Plus (Sep (Atom (pt p (.int 0))) R) (Sep (Atom (pt p (.int 1))) R)) :=
  (independent (put_number p x 0) (.store (.val _) (.val _)) (tight_atom _) R).either
    (independent (put_number p x 1) (.store (.val _) (.val _)) (tight_atom _) R)

/-- The third cell is reserved for the answer. The other nonempty
input group may contain just zero, just one, or both. -/
def questions (z : Value Loc) : HCtx Loc :=
  Upper (Atom (hsep (fun h => pt q (.int 0) h ∨ pt q (.int 1) h) (pt r z)))

private theorem read_eq {p q r i j z : Value Loc} {h : Heap Loc}
    (m : cells p q r i j z h) :
    ∃ g, (∀ a y, [cmd| *r := (*p == *q)] h a y ↔ y = some g) ∧
      hsep (pt r (.bool (decide (i = j)))) (fun _ => True) g := by
  unfold cells at m
  have l := load_cell m
  have n : load (val q) h = some j := by rw [hsep_swap] at m; exact load_cell m
  rw [← hsep_assoc,hsep_comm] at m
  have valid : ∃ s, r = .loc s := by
    obtain ⟨_,_,_,_,k,_⟩ := m
    exact pt_address k
  obtain ⟨s,rfl⟩ := valid
  obtain ⟨b,u,_,rfl⟩ := (cell_split s).mp m
  refine ⟨b.put s (some (.bool (decide (i = j)))),?_,(cell_split s).mpr ⟨b,u,trivial,rfl⟩⟩
  intro c y
  simp [store,equal,l,n,slot_val s (Heap.get_put ..)]

private theorem compare_hit (z : Value Loc) :
    Triple (Both (Upper (Atom fun h => ∃ i j, cells p q r i j z h))
      (Lower (Upper (Atom fun h => ∃ i, cells p q r i i z h))))
      [cmd| *r := (*p == *q)]
      (Lower (Upper (Atom (hsep (pt r (.bool true)) (fun _ => True))))) := by
  have all : Triple (Upper (Atom fun h => ∃ i j, cells p q r i j z h))
      [cmd| *r := (*p == *q)] (Upper (Atom (fun _ => True))) := by
    apply each
    rintro h ⟨i,j,m⟩ a
    obtain ⟨g,t,_⟩ := read_eq m
    exact ⟨by simp [t],⟨g,(t a _).mpr rfl⟩,fun _ _ => trivial⟩
  have yes : Triple (Upper (Atom fun h => ∃ i, cells p q r i i z h))
      [cmd| *r := (*p == *q)] (Upper (Atom (hsep (pt r (.bool true)) (fun _ => True)))) := by
    apply each
    rintro h ⟨i,m⟩ a
    obtain ⟨g,t,b⟩ := read_eq m
    refine ⟨by simp [t],⟨g,(t a _).mpr rfl⟩,?_⟩
    intro y n
    cases Option.some.inj ((t a _).mp n)
    simpa using b
  exact (all.focus yes).weaken (fun _ w => w.2)

/-- Choose a label irrespective of the current (possibly variable)
question. At least one match really occurs. -/
theorem match_true (x z : Value Loc) :
    Triple (Sep (Atom (pt p x)) (questions q r z))
      [cmd| choose(*p := 0, *p := 1) ;; *r := (*p == *q)]
      (Lower (Upper (Atom (hsep (pt r (.bool true)) (fun _ => True))))) := by
  apply (choose_framed p x (questions q r z)).bind
  apply (compare_hit p q r z).strengthen
  rintro s ⟨u,t,m,b,d,e⟩
  obtain ⟨l,k,rfl,j,n⟩ := plus_iff.mp m
  have question (h) (a : t.has h) : ∃ y : Value Loc, (y = .int 0 ∨ y = .int 1) ∧
      hsep (pt q y) (pt r z) h := by
    obtain ⟨v,w,i,y,bit,g⟩ := upper_atom.mp b a
    rcases bit with zero | one
    · exact ⟨.int 0,.inl rfl,v,w,i,y,zero,g⟩
    · exact ⟨.int 1,.inr rfl,v,w,i,y,one,g⟩
  constructor
  · apply upper_atom.mpr
    intro h a
    obtain ⟨v,w,i,y,bit,g⟩ := (e h).mp a
    obtain ⟨y',_,m⟩ := question w g
    rcases bit with zero | one
    · exact ⟨.int 0,y',v,w,i,y,(j v).mp zero,m⟩
    · exact ⟨.int 1,y',v,w,i,y,(n v).mp one,m⟩
  · obtain ⟨f,taken⟩ := t.live
    obtain ⟨y,pick,g⟩ := question f taken
    have label : ∃ w, (l.union k).has w ∧ pt p y w := by
      rcases pick with rfl|rfl
      · obtain ⟨w,a⟩ := l.live; exact ⟨w,.inl a,(j w).mp a⟩
      · obtain ⟨w,a⟩ := k.live; exact ⟨w,.inr a,(n w).mp a⟩
    obtain ⟨w,a,c⟩ := label
    have dis := d w a f taken
    have actual := (e (w.join f)).mpr ⟨w,f,dis,rfl,a,taken⟩
    refine ⟨Group.one (w.join f),by rintro _ rfl; exact actual,upper_atom.mpr ?_⟩
    rintro _ rfl
    exact ⟨y,w,f,dis,rfl,c,g⟩

private theorem crossed {i j k : Loc} (a : i ≠ j) (b : i ≠ k) (d : j ≠ k)
    (x y z : Value Loc) (bit : y = .int 0 ∨ y = .int 1) :
    ∃ s, Atom (cells (.loc i) (.loc j) (.loc k) x y z) s ∧
      Sep (Atom (pt (.loc i) x)) (questions (.loc j) (.loc k) z) s := by
  let h := Heap.cell i x
  let f := Heap.cell j y
  let g := Heap.cell k z
  have cross : h.disj (f.join g) :=
    (Heap.disj_join ..).mpr ⟨cell_disjoint a _ _,cell_disjoint b _ _⟩
  have fg : f.disj g := cell_disjoint d _ _
  refine ⟨Group.one (h.join (f.join g)),?_,Group.one h,Group.one (f.join g),?_,?_,?_,?_⟩
  · intro u
    simp only [cells,pt_loc,hsep,Group.one]
    constructor
    · rintro rfl
      exact ⟨h,_,cross,rfl,rfl,f,g,fg,rfl,rfl,rfl⟩
    · rintro ⟨_,_,_,rfl,rfl,_,_,_,rfl,rfl,rfl⟩; rfl
  · rw [pt_loc]; exact fun _ => Iff.rfl
  · apply upper_atom.mpr
    rintro _ rfl
    refine ⟨f,g,fg,rfl,?_,⟨_,rfl,rfl⟩⟩
    rcases bit with rfl|rfl
    · exact .inl ⟨_,rfl,rfl⟩
    · exact .inr ⟨_,rfl,rfl⟩
  · rintro _ rfl _ rfl; exact cross
  · intro u
    constructor
    · rintro rfl; exact ⟨h,_,cross,rfl,rfl,rfl⟩
    · rintro ⟨_,_,_,rfl,rfl,rfl⟩; rfl


/-- A genuine countermodel for a particular public cut. The two
independent products in the sum can use opposite singleton questions.
It is not a counterexample to the command or to sequencing. -/
theorem framed_choices_insufficient {i j k : Loc} (a : i ≠ j) (b : i ≠ k) (d : j ≠ k)
    (z : Value Loc) :
    let p := Value.loc i
    let q := Value.loc j
    let r := Value.loc k
    let R := questions q r z
    ¬ Triple (Plus (Sep (Atom (pt p (.int 0))) R) (Sep (Atom (pt p (.int 1))) R))
        [cmd| *r := (*p == *q)]
        (Lower (Upper (Atom (hsep (pt r (.bool true)) (fun _ => True))))) := by
  intro p q r R t
  obtain ⟨s,h,m⟩ := crossed a b d (.int 0) (.int 1) z (.inr rfl)
  obtain ⟨v,l,w⟩ := crossed a b d (.int 1) (.int 0) z (.inl rfl)
  obtain ⟨u,f,g,n,y⟩ := t.run (fixed_sees .allFree (s.union v))
    (plus_iff.mpr ⟨s,v,rfl,m,w⟩)
  obtain ⟨out,hit⟩ := g.live
  have yes := load_cell (upper_atom.mp y hit)
  obtain ⟨old,which,run⟩ := (fixed_exit f out).mp (n hit)
  have diff : ∃ x y, x ≠ y ∧ cells p q r x y z old := by
    rcases which with left | right
    · exact ⟨.int 0,.int 1,by simp,(h old).mp left⟩
    · exact ⟨.int 1,.int 0,by simp,(l old).mp right⟩
  obtain ⟨x,y,ne,oldCells⟩ := diff
  obtain ⟨_,eq,result⟩ := read_eq oldCells
  cases Option.some.inj ((eq _ _).mp run)
  have no := load_cell result
  simp [yes,ne] at no

theorem choose_second (x y z : Value Loc) :
    Triple (Atom (cells p q r x y z)) [cmd| choose(*q := 0, *q := 1)]
      (Plus (Atom (cells p q r x (.int 0) z)) (Atom (cells p q r x (.int 1) z))) := by
  unfold cells
  rw [hsep_swap (pt p x) (pt q y),hsep_swap (pt p x) (pt q (.int 0)),
    hsep_swap (pt p x) (pt q (.int 1))]
  exact choose_first q p r y x z

/-- Two independent choices give all four combinations. Each
contribution must be nonempty, including each false comparison. -/
theorem four_results (x y z : Value Loc) :
    let answer := fun i j b => Atom (cells p q r (.int i) (.int j) (.bool b))
    Triple (Atom (cells p q r x y z))
      [cmd| choose(*p := 0, *p := 1) ;; choose(*q := 0, *q := 1) ;; *r := (*p == *q)]
      (Plus (Plus (answer 0 0 true) (answer 0 1 false))
        (Plus (answer 1 0 false) (answer 1 1 true))) := by
  intro answer
  have check (i : Int) := (compare_cells p q r (.int i) (.int 0) z).plus
    (compare_cells p q r (.int i) (.int 1) z)
  have second := (choose_second p q r (.int 0) y z).plus (choose_second p q r (.int 1) y z)
  simpa [answer] using (choose_first p q r x y z).bind (second.bind ((check 0).plus (check 1)))

theorem match_program :
    Program [cmd| choose(*p := 0, *p := 1) ;; *r := (*p == *q)] :=
  .seq (.either (.store (.val _) (.val _)) (.store (.val _) (.val _)))
    (.store (.val _) (.equal (.load (.val _)) (.load (.val _))))

theorem four_program :
    Program [cmd| choose(*p := 0, *p := 1) ;; choose(*q := 0, *q := 1) ;; *r := (*p == *q)] :=
  .seq (.either (.store (.val _) (.val _)) (.store (.val _) (.val _)))
    (.seq (.either (.store (.val _) (.val _)) (.store (.val _) (.val _)))
      (.store (.val _) (.equal (.load (.val _)) (.load (.val _)))))

end
end CSL.Cmd
