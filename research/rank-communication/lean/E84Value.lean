import E84Sharp
import E84Constant
open Real Filter Topology
noncomputable section
namespace E84

/-- Concrete admissible storage budgets giving m within a constant of sqrt n. -/
def sample (n : ℕ) : ℕ := ⌊(n:ℝ) * (log n/2) / log 2⌋₊

lemma sample_bounds {n : ℕ} (hn : 0<n) :
    log n/2 - log 2 ≤ log (scale sample n) ∧ log (scale sample n) ≤ log n/2 := by
  have he : (0:ℝ)<n := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := log_nonneg h1
  have hfl : (↑(sample n):ℝ) ≤ (n:ℝ)*(log n/2)/log 2 :=
    Nat.floor_le (div_nonneg (by positivity) ltwo.le)
  have hfr : (n:ℝ)*(log n/2)/log 2 < (sample n:ℝ)+1 :=
    Nat.lt_floor_add_one _
  rw [scale,scale_log,le_div_iff₀ he,div_le_iff₀ he]
  constructor
  · linarith only [(div_lt_iff₀ ltwo).mp hfr,mul_le_mul_of_nonneg_right h1 ltwo.le]
  · linarith only [(le_div_iff₀ ltwo).mp hfl]

lemma sample_ok :
    Tendsto (scale sample) atTop atTop ∧ Tendsto (rate sample) atTop (𝓝 0) := by
  have he := ((Real.tendsto_log_atTop.comp nat_inf).atTop_div_const (by norm_num : (0:ℝ)<2))
  have ht : Tendsto (fun n : ℕ => exp (log n/2)) atTop atTop := Real.tendsto_exp_atTop.comp he
  constructor
  · refine tendsto_atTop_mono' atTop ?_ (ht.atTop_mul_const (exp_pos (-log 2)))
    filter_upwards [eventually_gt_atTop 0] with n hn
    change exp (log n / 2) * exp (-log 2) ≤ _
    rw [← exp_add,← sub_eq_add_neg]
    exact (le_log_iff_exp_le (power_pos _ _)).mp (sample_bounds hn).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ht.const_div_atTop (1:ℝ)) (Eventually.of_forall (rate_nn _)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he' : (0:ℝ)<n := by exact_mod_cast hn
    have hu := (log_le_iff_le_exp (power_pos _ _)).mp (sample_bounds hn).2
    change (scale sample n)/n ≤ 1/exp (log n/2)
    rw [div_le_div_iff₀ he' (exp_pos _),one_mul]
    refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add,add_halves,exp_log he']

theorem variational :
    IsGLB {x : ℝ | ∃ d, ∃ r : Shape d, x = r.C * exp (-r.A)} κ := by
  constructor
  · rintro a ⟨d,r,rfl⟩
    by_contra! he
    obtain ⟨b,hb,hk⟩ := exists_between he
    obtain ⟨n,hn1,hn2⟩ := ((asymptotic_converse sample_ok.2 hk).and
      (shape_upper r sample_ok.1 sample_ok.2 hb)).exists
    exact lt_asymm hn1 hn2
  · intro b hb
    by_contra! he
    obtain ⟨d,r,hr⟩ := Grid.approach he
    exact (not_le.mpr hr) (hb (show r.C*exp (-r.A) ∈ _ from ⟨d,r,rfl⟩))

theorem sharp_decimal {S : ℕ → ℕ} (hm : Tendsto (scale S) atTop atTop)
    (h0 : Tendsto (rate S) atTop (𝓝 0)) : ∀ᶠ n in atTop,
      (0.62975:ℝ)<scaledOpt S n ∧ scaledOpt S n < (0.62985:ℝ) := by
  have ht := tendsto_order.mp (sharp_limit hm h0)
  exact (ht.1 _ (lt_of_lt_of_le (by norm_num) Cert.kappa_decimal.1)).and
    (ht.2 _ (lt_of_le_of_lt Cert.kappa_decimal.2 (by norm_num)))
end E84
