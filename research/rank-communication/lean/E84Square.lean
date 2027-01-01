import E84Value
import E84Families
open Finset Filter Topology Real
noncomputable section
namespace E84.Sparse

lemma squares : Tendsto (fun j : ℕ => j^2) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact show n ≤ n^2 from by rw [sq]; exact Nat.le_mul_of_pos_left _ hn

lemma scale_square {j : ℕ} (hj : 0<j) :
    scale sample (j^2) ≤ j ∧
    (j:ℝ) / scale sample (j^2) ≤ exp (log 2 / (j:ℝ)^2) := by
  have h : (0:ℝ)<j := by exact_mod_cast hj
  have hn : (0:ℝ)<↑(j^2:ℕ) := by positivity
  have hu := (sample_bounds (pow_pos hj 2)).2
  have hf : ↑(j^2:ℕ)*(log ↑(j^2:ℕ)/2)/log 2 < (sample (j^2):ℝ)+1 :=
    Nat.lt_floor_add_one _
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hu hf
  have hs : 0<scale sample (j^2) := power_pos _ _
  constructor
  · apply (Real.log_le_log_iff hs h).mp
    linarith only [hu]
  · apply (log_le_iff_le_exp (div_pos h hs)).mp
    rw [log_div h.ne' hs.ne',scale,scale_log,Nat.cast_pow,sub_le_iff_le_add,← add_div,
      le_div_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ ltwo).mp hf]

lemma square_ratio :
    Tendsto (fun j : ℕ => (j:ℝ) / scale sample (j^2)) atTop (𝓝 1) := by
  have ht := ((nat_inf.comp squares).const_div_atTop (log 2)).rexp
  rw [Real.exp_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with j hj
    exact (one_le_div (power_pos _ _)).mpr (scale_square hj).1
  · filter_upwards [eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply,Nat.cast_pow]
    exact (scale_square hj).2

lemma union_tax :
    Tendsto (fun j : ℕ => log (((j^2:ℕ):ℝ)+1) / log 2 / j) atTop (𝓝 0) := by
  have h := ((nat_inf.const_div_atTop (log 2)).add
    ((log_sublinear.comp nat_inf).const_mul 2)).div_const (log 2)
  rw [mul_zero,add_zero,zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall (fun j => div_nonneg (div_nonneg
      (log_nonneg (le_add_of_nonneg_left (by positivity))) ltwo.le) (by positivity))
  · filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (1:ℝ)≤(j:ℝ)^2 := by exact_mod_cast (pow_pos hj 2)
    have he : 0<(j:ℝ) := by exact_mod_cast hj
    simp only [Nat.cast_pow,Function.comp_apply]
    have h1 := log_le_log (by positivity : (0:ℝ)<(j:ℝ)^2+1)
      (show (j:ℝ)^2+1 ≤ 2*(j:ℝ)^2 by linarith only [hj'])
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at h1
    calc
      _ ≤ (log 2+2*log j)/log 2/j :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 ltwo.le) he.le
      _ = _ := by ring

theorem cost_limit :
    Tendsto (fun j : ℕ =>
      ((optimal (j^2) (sample (j^2)):ℝ)+log (((j^2:ℕ):ℝ)+1)/log 2)/j)
        atTop (𝓝 κ) := by
  have he := (((sharp_limit sample_ok.1 sample_ok.2).comp squares).mul square_ratio).add union_tax
  rw [mul_one,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hs : 0<scale sample (j^2) := power_pos _ _
  simp only [Function.comp_apply,scaledOpt,rate,Nat.cast_pow]
  change scale sample (j ^ 2) / (j:ℝ) ^ 2 * _ * _ + _ = _
  field_simp
  ring

end E84.Sparse
