import E84Base

/-! A finite priority table. No continuous randomness or choice of tie-breaking law is needed. -/
noncomputable section
open Finset Real
namespace FDBlock
variable {U V I J : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype J]

def mean (f : U → ℝ) : ℝ := (∑ u, f u) / Fintype.card U

theorem mean_const [Nonempty U] (x : ℝ) : mean (fun _ : U => x) = x := by
  have h : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ _ h]

theorem mean_le {f g : U → ℝ} (h : ∀ u, f u ≤ g u) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ => h u) (by positivity)

theorem mean_sum (f : I → U → ℝ) : mean (fun u => ∑ i, f i u) = ∑ i, mean (f i) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]

theorem mean_add (f g : U → ℝ) :
    mean (fun u => f u + g u) = mean f + mean g := by simp [mean, sum_add_distrib, add_div]

theorem mean_mul (x : ℝ) (f : U → ℝ) :
    mean (fun u => x * f u) = x * mean f := by simp [mean, ← mul_sum, mul_div_assoc]

theorem independent [DecidableEq V] (f : V → U → ℝ) :
    mean (fun d : V → U => ∏ v, f v (d v)) = ∏ v, mean (f v) := by
  simp only [mean, prod_div_distrib, Fintype.prod_sum f, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

variable {M : ℕ}
def early (x : ℝ) (i : Fin M) : Prop := (i.val : ℝ) < x * M
instance (x : ℝ) (i : Fin M) : Decidable (early x i) := inferInstanceAs (Decidable (_ < (_ : ℝ)))

lemma count_early (x : ℝ) :
    #{i : Fin M | early x i} = min ⌈x * M⌉₊ M := by
  rw [← card_range (min _ M)]
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro i hi
    exact mem_range.mpr (lt_min (Nat.lt_ceil.mpr (mem_filter.mp hi).2) i.isLt)
  · intro i hi
    obtain ⟨hx, hm⟩ := lt_min_iff.mp (mem_range.mp hi)
    exact ⟨⟨i,hm⟩, mem_filter.mpr ⟨mem_univ _, Nat.lt_ceil.mp hx⟩, rfl⟩

def noHit (x : ℝ) (i : Fin M) : ℝ := if early x i then 0 else 1

lemma miss [NeZero M] (x : ℝ) :
    mean (noHit (M := M) x) ≤ exp (-x) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have h : mean (noHit (M := M) x) = 1 - (min ⌈x * M⌉₊ M : ℕ) / (M : ℝ) := by
    have he (i : Fin M) : noHit x i = 1 - (if early x i then (1 : ℝ) else 0) := by
      unfold noHit
      split <;> norm_num
    simp only [mean, he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_boole, count_early, sub_div, div_self hm.ne']
  rw [h]
  by_cases hx : ⌈x * M⌉₊ ≤ M
  · rw [min_eq_left hx]
    linarith [add_one_le_exp (-x), (le_div_iff₀ hm).mpr (Nat.le_ceil (x * M))]
  · rw [min_eq_right (le_of_not_ge hx), div_self hm.ne', sub_self]
    exact (exp_pos _).le

def hit (x : ℝ) (i : Fin M) : ℝ := if early x i then 1 else 0

lemma moment [NeZero M] {x : ℝ} (hx : 0 ≤ x) :
    mean (fun i : Fin M => exp (hit x i)) ≤ exp (exp 1 * (x + 1 / M)) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  calc
    _ ≤ mean (fun i : Fin M => 1 + exp 1 * hit x i) := by
      apply mean_le
      intro i
      unfold hit
      split <;> simp
    _ ≤ exp 1 * (x + 1 / M) + 1 := by
      rw [mean_add (fun _ => 1) (fun i => exp 1 * hit x i), mean_const, mean_mul,
        add_comm]
      gcongr
      simp only [mean, hit, sum_boole, count_early, Fintype.card_fin]
      rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
      exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := add_one_le_exp _

def misses [DecidableEq V] (F : Finset V) (L : ℝ) (d : V → Fin M) : ℝ :=
  ∏ v, if v ∈ F then noHit (L / F.card) (d v) else 1

theorem mean_miss [DecidableEq V] [NeZero M] {F : Finset V} (hf : F.Nonempty) (L : ℝ) :
    mean (misses (M := M) F L) ≤ exp (-L) := by
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hf.card_pos.ne'
  unfold misses
  rw [independent (fun v i => if v ∈ F then noHit (L / F.card) i else 1)]
  calc
    _ ≤ ∏ v, if v ∈ F then exp (-(L / F.card)) else (1 : ℝ) := by
      apply prod_le_prod
      · intro v _
        unfold mean
        exact div_nonneg (sum_nonneg (by intros; unfold noHit; split_ifs <;> norm_num)) (by positivity)
      · intro v _
        by_cases hv : v ∈ F
        · simpa only [if_pos hv] using (show mean (fun i : Fin M => if v ∈ F then noHit (L / F.card) i else 1) ≤ exp (-(L / F.card)) by simpa [hv] using miss (M := M) (L / F.card))
        · simp [hv, mean_const]
    _ = _ := by
      rw [← prod_filter]
      have h : univ.filter (fun v => v ∈ F) = F := by ext; simp
      rw [h, ← exp_sum, sum_const, nsmul_eq_mul, mul_neg, mul_div_cancel₀ _ hc]

def marks (w : V → ℝ) (L : ℝ) (d : V → Fin M) := univ.filter fun v => early (L * w v) (d v)

theorem mean_marks [DecidableEq V] [NeZero M] {L W : ℝ} (hL : 0 ≤ L)
    (hM : Fintype.card V ≤ M) (w : V → ℝ) (h : ∀ v, 0 ≤ w v) (hs : ∑ v, w v ≤ W) :
    mean (fun d : V → Fin M => exp ((marks w L d).card : ℝ)) ≤ exp (exp 1 * (L * W + 1)) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have he (d : V → Fin M) :
      exp ((marks w L d).card : ℝ) = ∏ v, exp (hit (L * w v) (d v)) := by
    rw [← exp_sum]
    simp [marks, hit, sum_boole]
  simp only [he]
  rw [independent (fun v i => exp (hit (L * w v) i))]
  calc
    _ ≤ ∏ v, exp (exp 1 * (L * w v + 1 / M)) := by
      apply prod_le_prod
      · intro v _
        exact div_nonneg (sum_nonneg (fun _ _ => (exp_pos _).le)) (by positivity)
      · exact fun v _ => moment (mul_nonneg hL (h v))
    _ ≤ _ := by
      rw [← exp_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have h' : (Fintype.card V : ℝ) / M ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hM)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hs hL) h') (exp_pos _).le)

end FDBlock
