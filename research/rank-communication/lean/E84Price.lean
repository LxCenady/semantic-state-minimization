import E84Achieve
import E84Round
open Real Filter Topology
noncomputable section
namespace E84
variable {S w : ℕ → ℕ} {d : ℕ} {c : ℝ}

lemma row_shift (d : ℕ) (hm : Tendsto (scale S) atTop atTop)
    (hw : ∀ n,0<w n) (hc : 0<c)
    (h : Tendsto (fun n => rate S n * w n) atTop (𝓝 c)) :
    Tendsto (fun n => ((rows (w n) n:ℝ)+d)/scale S n) atTop (𝓝 (1/c)) := by
  have he := ((pad_ratio hm hw h).div h hc.ne').add (hm.const_div_atTop (d:ℝ))
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm' := power_pos n (S n)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hw' : (0:ℝ)<w n := by exact_mod_cast hw n
  simp only [scale,rate,pad,Nat.cast_mul]
  field_simp
  ring

lemma slack_zero (hm : Tendsto (scale S) atTop atTop)
    (hw : ∀ n,0<w n) (h : Tendsto (fun n => rate S n * w n) atTop (𝓝 c)) :
    Tendsto (fun n => 2*log ((pad (w n) n:ℝ)+1)/n) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (pad (w n) n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ nat_inf
    exact Eventually.of_forall fun n => le_trans (Nat.cast_le.mpr (pad_lo (hw n)))
      (le_add_of_nonneg_right zero_le_one)
  have he := ((log_sublinear.comp hp).mul ((pad_ratio hm hw h).add
    (nat_inf.const_div_atTop 1))).const_mul 2
  rw [zero_mul,mul_zero] at he
  apply he.congr
  intro n
  simp only [Function.comp_apply,← add_div]
  rw [div_mul_div_cancel₀ (by positivity : (pad (w n) n:ℝ)+1≠0),← mul_div_assoc]

lemma price_eq (r : Shape d) (S k : ℕ) (hk0 : 0<k) {w n : ℕ} (hw : 0<w) (hn : 0<n) :
    (r.price k w - S*log 2)/n =
    2*log ((k*w:ℕ)+1:ℝ)/n +
    (((k*w:ℕ):ℝ)/n)*(log (((k:ℝ)+d)/power n S)-r.A+(d:ℝ)*penalty w) +
    (((k*w:ℕ):ℝ)-n)*(log (power n S)/n) := by
  have hk : (0:ℝ)<k := by exact_mod_cast hk0
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  rw [log_div (by positivity) (power_pos n S).ne',scale_log,Shape.price,penalty,Nat.cast_mul]
  field_simp
  ring

/-- Normalized excess bits, in nats per actual input, including final padding. -/
theorem price_limit (r : Shape d) (hm : Tendsto (scale S) atTop atTop)
    (h0 : Tendsto (rate S) atTop (𝓝 0))
    (hw : ∀ n,0<w n) (hc : 0<c)
    (h : Tendsto (fun n => rate S n * w n) atTop (𝓝 c)) :
    Tendsto (fun n => (r.price (rows (w n) n) (w n)-S n*log 2)/n)
      atTop (𝓝 (log (1/c)-r.A)) := by
  have ht := (((row_shift d hm hw hc h).log (by positivity)).sub_const r.A).add
     ((penalty_zero.comp (grows hc h0 h)).const_mul (d:ℝ))
  have he := ((slack_zero hm hw h).add ((pad_ratio hm hw h).mul ht)).add (pad_tax hm hw h)
  rw [mul_zero,add_zero,one_mul,zero_add,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (price_eq r (S n) (rows (w n) n) (Nat.succ_pos _) (hw n) hn).symm
end E84
