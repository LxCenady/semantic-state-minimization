import E84Lower
open Real Filter Topology
noncomputable section
namespace E84

lemma nat_inf : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

lemma log_sublinear : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  have h := continuous_negMulLog.continuousAt (x:=0)
  have hv := h.tendsto.comp (tendsto_id : Tendsto (fun t:ℝ => t) atTop atTop).inv_tendsto_atTop
  simpa only [Function.comp_def,Pi.inv_apply,id,negMulLog_zero,negMulLog_def,
    log_inv,neg_mul, mul_neg,neg_neg,div_eq_mul_inv,mul_comm,zero_mul,mul_zero,neg_zero] using hv

lemma penalty_zero : Tendsto penalty atTop (𝓝 0) := by
  have h := (nat_inf.const_div_atTop 1).add (log_sublinear.comp nat_inf)
  unfold penalty
  simpa only [Function.comp_def,add_div,zero_add] using h

def downsize (n w : ℕ) := n / w * w

lemma rounded_ratio {w : ℕ} (hw : 0<w) :
    Tendsto (fun n : ℕ => (downsize n w:ℝ)/n) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => ((n:ℝ)-downsize n w)/n) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg
      (sub_nonneg.mpr (by exact_mod_cast Nat.div_mul_le_self n w)) (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right
        (sub_le_iff_le_add'.mpr (by exact_mod_cast (Nat.lt_div_mul_add (a:=n) hw).le))
        (Nat.cast_nonneg _)) (nat_inf.const_div_atTop w)
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [sub_div,div_self hn'.ne']
  ring

def rate (S : ℕ → ℕ) (n : ℕ) := power n (S n) / n

lemma scale_log (n S : ℕ) : log (power n S) = (S:ℝ)*log 2/n := log_exp _

lemma power_ge_one (n S : ℕ) : 1 ≤ power n S :=
  one_le_exp_iff.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ltwo.le) (Nat.cast_nonneg _))

lemma extra_error {S : ℕ → ℕ} (h : Tendsto (rate S) atTop (𝓝 0)) {w : ℕ} (hw : 0<w) :
    Tendsto (fun n : ℕ => (S n:ℝ)*log 2/n - (S n:ℝ)*log 2/downsize n w) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => log (power n (S n))*((n:ℝ)-downsize n w)/n) atTop (𝓝 0) := by
    have h1 := h.mul_const (w:ℝ)
    rw [zero_mul] at h1
    refine squeeze_zero (fun n => div_nonneg (mul_nonneg (log_nonneg (power_ge_one _ _))
      (sub_nonneg.mpr (by exact_mod_cast Nat.div_mul_le_self n w))) (Nat.cast_nonneg _))
      (fun n => ?_) h1
    dsimp [rate]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul ((log_le_sub_one_of_pos (power_pos n (S n))).trans (sub_le_self _ zero_le_one))
       (sub_le_iff_le_add'.mpr (by exact_mod_cast (Nat.lt_div_mul_add (a:=n) hw).le))
       (sub_nonneg.mpr (by exact_mod_cast Nat.div_mul_le_self n w)) (power_pos _ _).le
  have hu := (hb.div (rounded_ratio hw) one_ne_zero).neg
  rw [zero_div,neg_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop w] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hw.trans_le hn
  have hm : (0:ℝ)<downsize n w := by exact_mod_cast Nat.mul_pos (Nat.div_pos hn hw) hw
  simp only [Pi.div_apply,scale_log]
  field_simp
  ring

def scaledOpt (S : ℕ → ℕ) (n : ℕ) := rate S n * optimal n (S n)

lemma block_asymptotic {S : ℕ → ℕ} (h : Tendsto (rate S) atTop (𝓝 0))
    {w : ℕ} (hw : 0<w) {a : ℝ} (ha : a < κ*exp (-penalty w)) :
    ∀ᶠ n in atTop, a < scaledOpt S n := by
  have hh := ((rounded_ratio hw).mul_const κ).mul (((extra_error h hw).sub_const (penalty w)).rexp)
  have hg := hh.sub (h.mul_const ((w:ℝ)/(2*log 2)))
  rw [zero_sub,one_mul,zero_mul,sub_zero] at hg
  filter_upwards [(tendsto_order.mp hg).1 a ha,eventually_ge_atTop w] with n ht hn
  have he := dense_block_lower (Nat.div_pos hn hw) hw
    (feasible_mono (Nat.div_mul_le_self n w) (optimal_works n (S n)))
  have hp : 0 ≤ rate S n := div_nonneg (power_pos _ _).le (Nat.cast_nonneg _)
  refine ht.trans_le ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left he hp))
  dsimp only [rate,power,downsize]
  rw [sub_sub,exp_sub,exp_add]
  simp only [neg_mul,neg_div,exp_sub,exp_neg]
  ring

/-- The lower half of the joint limit only needs the scale to be sublinear.
Choose a fixed block width first, then send that width to infinity. -/
theorem asymptotic_converse {S : ℕ → ℕ} (h : Tendsto (rate S) atTop (𝓝 0))
    {a : ℝ} (ha : a < κ) : ∀ᶠ n in atTop, a < scaledOpt S n := by
  have hc := penalty_zero.neg.rexp.const_mul κ
  rw [neg_zero,exp_zero,mul_one] at hc
  obtain ⟨w,hwa,hw⟩ := ((tendsto_order.mp hc).1 a ha |>.and (eventually_gt_atTop 0)).exists
  exact block_asymptotic h hw hwa
end E84
