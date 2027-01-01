import Extremal
noncomputable section
open Real
namespace FDBlock
variable {b r : ℕ}
lemma logtwo : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

lemma overhead_range (b r : ℕ) : 0 ≤ overheadBits b r ∧ overheadBits b r ≤ u b r := by
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  unfold overheadBits u bitsLog
  constructor
  · exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) hl.le
  · apply div_le_div_of_nonneg_right _ hl.le
    apply log_le_log (by positivity)
    gcongr
    linarith [show 0 < (2 : ℝ)^b by positivity]

lemma gamma_range (hb : 0 < b) (r : ℕ) :
    0 ≤ Gamma b r ∧ Gamma b r ≤ min 1 (u b r / b) := by
  obtain ⟨h1,h2⟩ := theorem_A hb r
  obtain ⟨hn,hu⟩ := overhead_range b r
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hd : 0 ≤ D b r := by unfold D; split <;> positivity
  refine ⟨(div_nonneg hd (by positivity)).trans h1,h2.trans (le_min ?_ ?_)⟩
  · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hp.le)
  · exact (div_le_div_of_nonneg_left hn hp (le_add_of_nonneg_right hn)).trans
      (div_le_div_of_nonneg_right hu hp.le)

lemma u_le (b r : ℕ) : u b r ≤ 2 * ((r : ℝ) / (2:ℝ)^b) := by
  rw [u,bitsLog,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  have h := log_le_sub_one_of_pos (show 0 < 1 + (r:ℝ) / (2:ℝ)^b by positivity)
  linarith [mul_le_mul_of_nonneg_left logtwo (show 0 ≤ (r:ℝ) / (2:ℝ)^b by positivity)]

lemma rounded (b r : ℕ) : min (b:ℝ) (u b r) ≤ 2 * D b r := by
  unfold D
  split
  · exact (min_le_right _ _).trans (u_le _ _)
  · next h =>
    have hr : (2:ℝ)^b ≤ r := by exact_mod_cast le_of_not_gt h
    have hu : 1 ≤ u b r := by
      rw [u,bitsLog,le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),one_mul]
      exact log_le_log (by norm_num) (by linarith [(one_le_div (by positivity : 0 < (2:ℝ)^b)).mpr hr])
    have h1 : (1:ℝ) ≤ ⌊u b r⌋₊ := by
      exact_mod_cast (Nat.le_floor (by simpa using hu : ((1:ℕ):ℝ) ≤ u b r))
    rw [dense,Nat.cast_min,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((min_le_right _ _).trans (by linarith [Nat.lt_floor_add_one (u b r)]))

theorem uniform_order (hb : 0 < b) (r : ℕ) :
    1/16 * min 1 (u b r / b) ≤ Gamma b r ∧ Gamma b r ≤ min 1 (u b r / b) := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨le_trans ?_ (theorem_A hb r).1,(gamma_range hb r).2⟩
  have hm : min 1 (u b r / b) = min (b:ℝ) (u b r) / b := by
    rw [← min_div_div_right h.le,div_self h.ne']
  rw [hm]
  rw [le_div_iff₀ (by positivity)]
  have he : 1 / 16 * (min (b:ℝ) (u b r) / b) * (8*b) = min (b:ℝ) (u b r) / 2 := by
    field_simp
    ring
  rw [he]
  linarith [rounded b r]

theorem zero_extra (hb : 0 < b) : Gamma b 0 = 0 := by
  obtain ⟨h1,h2⟩ := gamma_range hb 0
  exact le_antisymm (by simpa [u,bitsLog] using h2) h1

lemma sparse_estimate (hb : 0 < b) (h : r < 2^b) :
    (r:ℝ) / (8 * b * (2:ℝ)^b) ≤ Gamma b r ∧
    Gamma b r ≤ (r:ℝ) / (2 * log 2 * b * (2:ℝ)^b) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨h1,h2⟩ := theorem_A hb r
  rw [D,if_pos h] at h1
  have hn := (overhead_range b r).1
  refine ⟨le_trans (by apply le_of_eq;ring) h1,
    (h2.trans (div_le_div_of_nonneg_left hn hp (le_add_of_nonneg_right hn))).trans ?_⟩
  unfold overheadBits bitsLog
  have hh := log_le_sub_one_of_pos (show 0 < 1+(r:ℝ)/(2*(2:ℝ)^b) by positivity)
  exact le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hl.le) hp.le)
    (le_of_eq (by ring))

#print axioms uniform_order
#print axioms zero_extra
#print axioms sparse_estimate
end FDBlock
