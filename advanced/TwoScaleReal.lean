import TwoScaleFamilies

/-! Compare the integral capacity used for packing with the paper's
real-valued expression, uniformly over all positive window sizes. -/
namespace SSM.TwoScale
noncomputable section

def realScale (a b N K : ℕ) : ℝ := (1 + (N:ℝ))^a * (1 + (N:ℝ)/(K:ℝ))^b

theorem ratio_bounds (N K : ℕ) (hk : 0 < K) :
    (↑(1+N/K) : ℝ) ≤ 1 + (N:ℝ)/K ∧
    1 + (N:ℝ)/K ≤ 2 * (↑(1+N/K) : ℝ) := by
  have p : 0 < (K:ℝ) := by exact_mod_cast hk
  have lo : (↑(N/K) : ℝ) * K ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N K
  have hi : (N:ℝ) < (↑(1+N/K):ℝ) * K := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (show N/K < 1+N/K by omega)
  have one : (1:ℝ) ≤ (↑(1+N/K):ℝ) := by exact_mod_cast Nat.le_add_right 1 _
  constructor
  · rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left ((le_div_iff₀ p).mpr lo) _
  · linarith [(div_lt_iff₀ p).mpr hi]

theorem scale_le_real (a b N K : ℕ) (hk : 0 < K) :
    (scale a b N K:ℝ) ≤ realScale a b N K := by
  rw [realScale,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (ratio_bounds N K hk).1 _) (by positivity)

theorem real_le_scale (a b N K : ℕ) (hk : 0 < K) :
    realScale a b N K ≤ 2^b * (scale a b N K:ℝ) := by
  rw [realScale,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (ratio_bounds N K hk).2 _) (by positivity)

end
end SSM.TwoScale
#print axioms SSM.TwoScale.scale_le_real
#print axioms SSM.TwoScale.real_le_scale
