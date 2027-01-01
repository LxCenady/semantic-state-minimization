import E84BandLimit
import E84Compare

/-! Quantitative small-size result for the extremal full-chain problem.
The strict comparison concerns the explicit expression in Theorem 1.3
of arXiv:2607.11311v1, not the variational equality in Theorem 1.1. -/
open Real
noncomputable section
namespace E84
variable {σ : ℝ}

theorem Sparse.remainder (hp : 0<σ) :
    0 ≤ σ/κ - best σ ∧ σ/κ - best σ ≤ (log 2/κ)*σ^2 := by
  refine ⟨sub_nonneg.mpr (best_upper hp.le),?_⟩
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-σ*log 2))
    (div_pos hp kappa_pos).le
  have e := h.trans (band_lower hp)
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

namespace Arc

lemma mean_interp (hp : 0<σ) (hu : σ<1) : interp σ ≤ σ := by
  obtain ⟨h,_,_,hw,hw'⟩ := floor_bounds hp hu
  let x := -(weight σ * log (stepK σ)+(1-weight σ)*log (stepK σ+1))
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-log (stepK σ)-x)) hw
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-log (stepK σ+1)-x))
    (sub_nonneg.mpr hw')
  rw [exp_sub,exp_neg,exp_log h] at h1
  rw [exp_sub,exp_neg,exp_log (by positivity)] at h2
  have h3 : 1 ≤ weight σ*((stepK σ)⁻¹/exp x) +
      (1-weight σ)*((stepK σ+1)⁻¹/exp x) := by
    unfold x at *
    linarith only [h1,h2]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff₀ (exp_pos _),one_mul] at h3
  refine h3.trans_eq ?_
  rw [weight]
  have := show 0<stepK σ+1 by positivity
  field_simp
  ring

lemma strict_band (hp : 0<σ) (hu : σ≤1/125) :
    explicit σ < σ/κ*exp (-σ*log 2) := by
  have hlo : σ<1 := by linarith
  have he : κ^3 ≤ (0.62982:ℝ)^3 :=
    pow_le_pow_left₀ kappa_pos.le Cert.kappa_decimal.2 3
  have hr := log_lt_log (mul_pos (pow_pos kappa_pos 3) (by norm_num : (0:ℝ)<2^2))
    (show κ^3 * 2^2 < (1:ℝ) by linarith only [he])
  rw [log_mul (by have := kappa_pos; positivity) (by norm_num),log_pow,log_pow,log_one] at hr
  norm_num only [Nat.cast_ofNat] at hr
  have hi : I*(1-σ)+σ < 2/3 := by
    linarith only [mul_le_mul_of_nonneg_right arc_upper (sub_nonneg.mpr hlo.le),hu]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mean_interp hp hlo) (exp_pos _).le) ?_
  rw [div_eq_mul_inv,mul_assoc σ,← exp_log kappa_pos,← exp_neg,← exp_add]
  apply mul_lt_mul_of_pos_left _ hp
  apply exp_lt_exp.mpr
  linarith only [hr,mul_lt_mul_of_pos_right hi ltwo]

theorem explicit_strict (hp : 0<σ) (hu : σ≤1/125) :
    explicit σ < Sparse.best σ :=
  (strict_band hp hu).trans_le (Sparse.band_lower hp)

end Arc
end E84
