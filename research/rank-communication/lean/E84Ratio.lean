import E84Bucket
import E84Sharp
open Filter Topology Real
noncomputable section
namespace E84.Bucket

def budget (b : ℕ → ℕ) (n : ℕ) := n*b n
def flat (b : ℕ → ℕ) (n : ℕ) := center (widest n (2^(b n)))

lemma rate_eq (b : ℕ → ℕ) {n : ℕ} (hn : 0<n) : rate (budget b) n= (↑(2^(b n):ℕ):ℝ)/n := by
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  simp only [rate,budget,power,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc,mul_div_cancel_left₀ _ hr.ne',exp_nat_mul,exp_log (by norm_num)]

lemma rate_ratio {b : ℕ → ℕ} (h : Tendsto (rate (budget b)) atTop (𝓝 0)) :
    Tendsto (fun n => rate (budget b) n * widest n (2^(b n))) atTop (𝓝 1) := by
  have hh := h.const_add 1
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hr : (0:ℝ)<n := by exact_mod_cast hn
    rw [rate_eq b hn,div_mul_eq_mul_div,one_le_div hr]
    exact_mod_cast (widest_bounds n (by positivity : 0<2^(b n))).1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  rw [rate_eq b hn,div_mul_eq_mul_div,div_le_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
  exact_mod_cast (widest_bounds n (by positivity : 0<2^(b n))).2

theorem flat_limit {b : ℕ → ℕ} (h : Tendsto (rate (budget b)) atTop (𝓝 0)) :
    Tendsto (fun n => rate (budget b) n * flat b n) atTop (𝓝 1) := by
  have ht := rate_ratio h
  have hu := ht.mul (asymptotic.comp (grows zero_lt_one h ht))
  rw [one_mul] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : 0 < widest n (2^b n) := by
    have he := (widest_bounds n (by positivity : 0<2^b n)).1
    by_contra! e
    rw [show widest n (2^b n)=0 by omega,mul_zero] at he
    omega
  have hh' : (0:ℝ)<widest n (2^b n) := by exact_mod_cast hh
  simp only [flat,Function.comp_apply]
  rw [mul_assoc,mul_div_cancel₀ _ hh'.ne']

/-- Best worst-case answer with arbitrary summaries divided by the best
worst-case answer of fixed contiguous b-bit-per-row label partitions. -/
theorem relative_limit {b : ℕ → ℕ} (hm : Tendsto (scale (budget b)) atTop atTop)
    (h : Tendsto (rate (budget b)) atTop (𝓝 0)) :
    Tendsto (fun n => (optimal n (budget b n):ℝ)/flat b n) atTop (𝓝 κ) := by
  have he := (sharp_limit hm h).div (flat_limit h) one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (rate_pos _ hn).ne'

theorem saving_limit {b : ℕ → ℕ} (hm : Tendsto (scale (budget b)) atTop atTop)
    (h : Tendsto (rate (budget b)) atTop (𝓝 0)) :
    Tendsto (fun n => 1-(optimal n (budget b n):ℝ)/flat b n) atTop (𝓝 (1-κ)) :=
  (relative_limit hm h).const_sub 1
end E84.Bucket
