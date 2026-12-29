import RowsProfile

/-! Real-valued scale in the full-profile statement, with uniform constants. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
open scoped Classical

def realScale (N K : ℕ) : ℝ := 1 + (N:ℝ)/((K:ℝ)+1)

theorem scale_bounds (N K : ℕ) :
    (scale N K : ℝ) ≤ realScale N K ∧ realScale N K ≤ 2 * (scale N K : ℝ) := by
  have p : (0:ℝ) < (K:ℝ)+1 := by positivity
  have lo : (↑(N/(K+1)) : ℝ) * ((K:ℝ)+1) ≤ (N:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N (K+1)
  have hi : (N:ℝ) < (scale N K : ℝ) * ((K:ℝ)+1) := by exact_mod_cast scale_gt N K
  have one : (1:ℝ) ≤ (scale N K : ℝ) := by unfold scale; push_cast; linarith
  constructor
  · rw [realScale,scale,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_left ((le_div_iff₀ p).mpr lo) _
  · rw [realScale]
    linarith [(div_lt_iff₀ p).mpr hi]

namespace Menu
variable {I A : Type} {L : ℕ} [Fintype I] [Fintype A] (d : I → Dictionary A L)

theorem real_upper (N K : ℕ) :
    (Fintype.card ((controller d).State N K) : ℝ) ≤
      (Fintype.card (controller d).Control * ((4:ℝ)*(L+1)) ^ Fintype.card I) *
      realScale N K ^ rho (profile d) K := by
  have h : (Fintype.card ((controller d).State N K) : ℝ) ≤
      (Fintype.card (controller d).Control * ((4:ℝ)*(L+1)) ^ Fintype.card I) *
      (scale N K : ℝ) ^ rho (profile d) K := by exact_mod_cast (profile_upper d N K).1
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scale_bounds N K).1 _) (by positivity))

theorem real_lower (N K : ℕ) {S : Type} [Fintype S]
    (encode : Stream A → S) (read : S → ℕ → Table A → I → ℚ)
    (ok : ∀ x, x.length ≤ N → read (encode x) x.length (pooled K (rows x)) =
      score (profile d) (rows x)) :
    realScale N K ^ rho (profile d) K ≤
      ((2:ℝ) * factor (Fintype.card I) (Fintype.card (State d))) ^ Fintype.card I *
        Fintype.card S := by
  have nonneg : 0 ≤ realScale N K := by unfold realScale; positivity
  refine (pow_le_pow_left₀ nonneg (scale_bounds N K).2 _).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (rho_bound d K))
  · exact_mod_cast profile_lower d N K encode read ok
  · positivity
  · positivity

end Menu
end
end SSM.Rows
#print axioms SSM.Rows.Menu.real_upper
#print axioms SSM.Rows.Menu.real_lower
