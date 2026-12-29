import ExposedRows
import ExposedSeparate

/-! Equivalence on arbitrary nonnegative real circulations agrees with
equivalence on rooted loops. Strict exposure has the same class witnesses
on the rich loops used for the common-suffix lower bound. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset SSM.CycleDefect Separation
variable {Q A J : Type} (d : System Q A J)

def visits (p : Q) : List A → Q × A → ℝ
  | [], _ => 0
  | a::v, e => (if e = (p,a) then 1 else 0) + visits (d.step p a) v e

theorem visits_nn (p : Q) (w : List A) (e : Q × A) : 0 ≤ d.visits p w e := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [visits]
    exact add_nonneg (by split <;> norm_num) (ih _)

theorem visits_append (p : Q) (u v : List A) (e : Q × A) :
    d.visits p (u++v) e = d.visits p u e + d.visits (run d.step p u) v e := by
  induction u generalizing p with
  | nil => simp [visits,run]
  | cons a u ih => rw [List.cons_append,visits,ih,visits,run,add_assoc]

theorem covered (l : List (Q × A)) (e : Q × A) (h : e ∈ l) :
    0 < d.visits d.o (d.visit l).word e := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [visit,Loop.join,visits_append,(d.gadget a).closed]
    rcases List.mem_cons.mp h with rfl|tail
    · apply add_pos_of_pos_of_nonneg _ (d.visits_nn _ _ _)
      rw [gadget,visits_append,show run d.step d.o (d.access e.1) = e.1 from
        (d.connected _ _).choose_spec,visits]
      exact add_pos_of_nonneg_of_pos (d.visits_nn _ _ _)
        (add_pos_of_pos_of_nonneg (by simp) (d.visits_nn _ _ _))
    · exact add_pos_of_nonneg_of_pos (d.visits_nn _ _ _) (ih tail)

variable [Fintype Q] [Fintype A]

theorem visit_sum (p : Q) (a : A) (v : List A) (f : Q × A → ℝ) :
    ∑ e, f e * d.visits p (a::v) e =
      f (p,a) + ∑ e, f e * d.visits (d.step p a) v e := by
  simp [visits,mul_add,sum_add_distrib,mul_ite]

theorem visit_balance (p : Q) (w : List A) (q : Q) :
    ∑ e, (d.incidence q e:ℝ) * d.visits p w e =
      (mark p q:ℝ) - mark (run d.step p w) q := by
  induction w generalizing p with
  | nil => simp [visits,run]
  | cons a w ih =>
    rw [visit_sum,ih,incidence,Int.cast_sub,run]
    ring

theorem visit_form (p : Q) (w : List A) (i : J) :
    d.form (d.visits p w) i = (d.total p w i:ℝ) := by
  unfold form
  induction w generalizing p with
  | nil => simp [visits,total,score]
  | cons a w ih =>
    rw [visit_sum,ih]
    exact (Int.cast_add _ _).symm

theorem visit_flow (w : d.Loop) : d.Circulation (d.visits d.o w.word) := by
  refine ⟨d.visits_nn _ _,fun q => ?_⟩
  rw [visit_balance,w.closed,sub_self]

theorem equiv_iff (i j : J) :
    d.Equivalent i j ↔ ∀ w : d.Loop, w.val i = w.val j := by
  constructor
  · intro h w
    have e := h _ (d.visit_flow w)
    rw [visit_form,visit_form] at e
    exact_mod_cast e
  · intro h x hx
    rcases lt_trichotomy (d.form x i) (d.form x j) with l|e|l
    · obtain ⟨w,_,g⟩ := d.lift_strict (i:=j) (L:={i}) hx (by simpa using l)
      exact (ne_of_lt (g _ (mem_singleton_self _)) (h w)).elim
    · exact e
    · obtain ⟨w,_,g⟩ := d.lift_strict (i:=i) (L:={j}) hx (by simpa using l)
      exact (ne_of_lt (g _ (mem_singleton_self _)) (h w).symm).elim

variable [Fintype J]

theorem exposed_rep {i : J} (h : d.Exposed i) : d.Represents i := by
  obtain ⟨x,flow,_,wins⟩ := h
  let L := univ.filter fun j => ¬d.Equivalent i j
  obtain ⟨w,rich,best⟩ := d.lift_strict (i:=i) (L:=L) flow
    (fun j hj => wins j (mem_filter.mp hj).2)
  refine ⟨w,rich,fun j => ?_,fun j e v => ?_⟩
  · by_cases g : d.Equivalent i j
    · exact ((d.equiv_iff _ _).mp g w).symm.le
    · exact (best j (mem_filter.mpr ⟨mem_univ _,g⟩)).le
  · have g : d.Equivalent i j := Classical.byContradiction fun no =>
      ne_of_lt (best j (mem_filter.mpr ⟨mem_univ _,no⟩)) e
    exact ((d.equiv_iff _ _).mp g v).symm

omit [Fintype Q] [Fintype A] in
/-- Large repetitions followed by any fixed perturbation preserve all
strict comparisons. -/
theorem perturb (x y : d.Loop) : ∃ n : ℕ, ∀ i j, x.val i < x.val j →
    ((x.times n).join y).val i < ((x.times n).join y).val j := by
  let n := univ.sup (fun e : J × J => (y.val e.1-y.val e.2).natAbs) + 1
  refine ⟨n,?_⟩
  intro i j gt
  have h : (y.val i-y.val j).natAbs < n :=
    Nat.lt_succ_of_le (le_sup (f:=fun e : J × J => (y.val e.1-y.val e.2).natAbs)
      (mem_univ (i,j)))
  have le := mul_le_mul_of_nonneg_left (show x.val i+1 ≤ x.val j from gt) (Int.ofNat_nonneg n)
  rw [mul_add,mul_one] at le
  rw [Loop.join_val,Loop.join_val,Loop.times_val,Loop.times_val]
  omega

theorem exposed_of_strict {w : d.Loop} {i : J}
    (strict : ∀ j, ¬d.Equivalent i j → w.val j < w.val i) : d.Exposed i := by
  obtain ⟨n,h⟩ := d.perturb w d.universal
  let u := (w.times n).join d.universal
  refine ⟨_,d.visit_flow u,fun e => ?_,fun j hj => ?_⟩
  · simp only [u,Loop.join,visits_append,(w.times n).closed]
    exact add_pos_of_nonneg_of_pos (d.visits_nn _ _ _) (d.covered _ _ (by simp))
  · rw [visit_form,visit_form]
    have le : d.total d.o u.word j < d.total d.o u.word i := h _ _ (strict j hj)
    exact_mod_cast le

theorem represents_iff (i : J) : d.Represents i ↔ d.Exposed i := by
  refine ⟨?_,d.exposed_rep⟩
  rintro ⟨w,_,win,same⟩
  refine d.exposed_of_strict (w:=w) ?_
  intro j diff
  exact lt_of_le_of_ne (win j) (fun eq => diff ((d.equiv_iff _ _).mpr
    fun z => (same j eq z).symm))

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.represents_iff
