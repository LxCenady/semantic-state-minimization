import ExposedClasses

/-! Every rooted loop, and hence every nonnegative real circulation, has
a winner among any complete choice of exposed representatives. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Separation Finset
variable {Q A J : Type} [Fintype Q] [Fintype A] [Fintype J] [Nonempty J]
  (d : System Q A J)

def Reps (L : Finset J) := (∀ i ∈ L, d.Exposed i) ∧
  ∀ i, d.Exposed i → ∃ j ∈ L, d.Equivalent i j

omit [Fintype Q] [Fintype A] [Nonempty J] in
theorem refine_ties (x : d.Loop) :
    ∃ y : d.Loop, (∀ i j, x.val i < x.val j → y.val i < y.val j) ∧
      ∀ i j, y.val i = y.val j → ∀ z : d.Loop, z.val i = z.val j := by
  let ties (w : d.Loop) := univ.filter (fun e : J × J => w.val e.1 = w.val e.2)
  let keeps (w : d.Loop) := ∀ i j, x.val i < x.val j → w.val i < w.val j
  have ex : ∃ n, ∃ y, keeps y ∧ (ties y).card = n :=
    ⟨_,x,fun _ _ e => e,rfl⟩
  obtain ⟨w,prop,e⟩ := Nat.find_spec ex
  refine ⟨w,prop,?_⟩
  intro i j eq z
  obtain ⟨n,dom⟩ := d.perturb w z
  let y := (w.times n).join z
  have good : keeps y := fun a b h => dom _ _ (prop a b h)
  have sub : ties y ⊆ ties w := by
    intro p hp
    have equal : y.val p.1 = y.val p.2 := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases lt_trichotomy (w.val p.1) (w.val p.2) with l|l|l
    · exact (ne_of_lt (dom _ _ l) equal).elim
    · exact l
    · exact (ne_of_lt (dom _ _ l) equal.symm).elim
  have ge : (ties w).card ≤ (ties y).card := by
    rw [e]
    exact Nat.find_min' ex ⟨y,good,rfl⟩
  have mem : (i,j) ∈ ties y := by
    rw [eq_of_subset_of_card_le sub ge]
    exact mem_filter.mpr ⟨mem_univ _,eq⟩
  have same : y.val i = y.val j := (mem_filter.mp mem).2
  simpa only [y,Loop.join_val,Loop.times_val,eq,add_right_inj] using same

omit [Nonempty J] in
theorem choose_reps : ∃ L : Finset J, d.Reps L ∧
    ∀ i ∈ L, ∀ j ∈ L, d.Equivalent i j → i = j := by
  let all := univ.filter d.Exposed
  have base : d.Reps all := ⟨fun i h => (mem_filter.mp h).2,
    fun i h => ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,fun _ _ => rfl⟩⟩
  have ex : ∃ n, ∃ L, d.Reps L ∧ L.card = n := ⟨_,all,base,rfl⟩
  obtain ⟨L,reps,e⟩ := Nat.find_spec ex
  refine ⟨L,reps,?_⟩
  intro i hi j hj eq
  apply Classical.byContradiction
  intro ne
  have smaller : d.Reps (L.erase i) := by
    refine ⟨fun k hk => reps.1 _ (mem_erase.mp hk).2,?_⟩
    intro k hk
    obtain ⟨s,hs,es⟩ := reps.2 k hk
    by_cases h : s = i
    · subst s
      exact ⟨j,mem_erase.mpr ⟨Ne.symm ne,hj⟩,fun x hx => (es x hx).trans (eq x hx)⟩
    · exact ⟨s,mem_erase.mpr ⟨h,hs⟩,es⟩
  have lt := card_lt_card (erase_ssubset hi)
  exact Nat.find_min ex (lt.trans_eq e) ⟨_,smaller,rfl⟩

theorem exposed_wins (x : d.Loop) : ∃ i, d.Exposed i ∧ Wins x.val i := by
  obtain ⟨y,strict,ties⟩ := d.refine_ties x
  obtain ⟨i,_,best⟩ := exists_max_image univ y.val univ_nonempty
  have win : Wins y.val i := fun j => best j (mem_univ _)
  refine ⟨i,d.exposed_of_strict (w:=y) ?_,fun j => le_of_not_gt ?_⟩
  · intro j diff
    exact lt_of_le_of_ne (win j) (fun e => diff ((d.equiv_iff _ _).mpr (ties i j e.symm)))
  · exact fun h => not_lt_of_ge (win j) (strict i j h)

theorem reps_win {L : Finset J} (reps : d.Reps L) (x : d.Loop) :
    ∃ j ∈ L, Wins x.val j := by
  obtain ⟨i,ex,win⟩ := d.exposed_wins x
  obtain ⟨j,hj,e⟩ := reps.2 i ex
  exact ⟨j,hj,fun t => (win t).trans_eq ((d.equiv_iff _ _).mp e x)⟩

theorem reps_dominate {L : Finset J} (reps : d.Reps L) (i : J)
    {x : Q × A → ℝ} (flow : d.Circulation x) :
    ∃ j ∈ L, d.form x i ≤ d.form x j := by
  apply Classical.byContradiction
  intro no
  have beats (j) (hj : j ∈ L) : d.form x j < d.form x i :=
    lt_of_not_ge fun h => no ⟨j,hj,h⟩
  obtain ⟨w,_,hw⟩ := d.lift_strict flow beats
  obtain ⟨j,hj,best⟩ := d.reps_win reps w
  exact not_lt_of_ge (best i) (hw j hj)

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.reps_dominate
