import E84Base

/-! Geometric mean of binary entropy, with units fixed in the definition. -/
open Real MeasureTheory Filter intervalIntegral
noncomputable section
namespace E84

def H (x : ℝ) := binEntropy x / log 2
def g (x : ℝ) := log (H x)
def κ := Real.exp (∫ x in (0:ℝ)..1, g x)

lemma ltwo : 0 < log 2 := log_pos (by norm_num)
lemma cont_H : Continuous H := binEntropy_continuous.div_const _
@[simp] lemma H_zero : H 0 = 0 := by simp [H]
@[simp] lemma H_one : H 1 = 0 := by simp [H]
@[simp] lemma H_half : H (2⁻¹) = 1 := by
  unfold H
  rw [binEntropy_eq_log_two.mpr rfl,div_self ltwo.ne']

lemma H_symm (x) : H (1-x) = H x := by simp [H,binEntropy_one_sub]
lemma g_symm (x) : g (1-x) = g x := by simp [g,H_symm]

lemma H_nonneg {x} (h : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ H x :=
  div_nonneg (binEntropy_nonneg h.1 h.2) ltwo.le

lemma H_pos {x} (h : x ∈ Set.Ioo (0:ℝ) 1) : 0 < H x :=
  div_pos (binEntropy_pos h.1 h.2) ltwo

lemma H_le (x) : H x ≤ 1 :=
  (div_le_one ltwo).mpr binEntropy_le_log_two

lemma H_concave : ConcaveOn ℝ (Set.Icc 0 1) H := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul,H,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hc ltwo.le

lemma H_chord {x t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : 0 ≤ x) (hxt : x ≤ t) : (x/t)*H t ≤ H x := by
  have h := H_concave.2 (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.le,ht1⟩)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (div_nonneg hx ht.le) (sub_nonneg.mpr ((div_le_one ht).mpr hxt)) (by ring)
  simpa [smul_eq_mul,div_mul_cancel₀ _ ht.ne'] using h

lemma H_line {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 2⁻¹) : 2*x ≤ H x := by
  have e := H_chord (by norm_num : (0:ℝ)<2⁻¹) (by norm_num) hx h
  rw [H_half, div_inv_eq_mul, mul_one, mul_comm x] at e
  exact e

lemma H_mono : MonotoneOn H (Set.Icc 0 2⁻¹) :=
  fun _ hx _ hy h => div_le_div_of_nonneg_right
    (binEntropy_strictMonoOn.monotoneOn hx hy h) ltwo.le

lemma H_anti : AntitoneOn H (Set.Icc 2⁻¹ 1) :=
  fun _ hx _ hy h => div_le_div_of_nonneg_right
    (binEntropy_strictAntiOn.antitoneOn hx hy h) ltwo.le

lemma g_nonpos {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : g x ≤ 0 :=
  log_nonpos (H_nonneg h) (H_le x)

lemma g_int_left : IntervalIntegrable g volume 0 2⁻¹ := by
  have h : IntervalIntegrable Real.log volume 0 2⁻¹ := intervalIntegrable_log'
  refine h.mono_fun (cont_H.measurable.log.aestronglyMeasurable) ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have xa := hx.1
  have xb := hx.2
  have hx1 : x ≤ 1 := by linarith
  have hlt : x ≤ H x := by linarith [H_line xa.le xb]
  change ‖g x‖ ≤ ‖log x‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (g_nonpos ⟨xa.le,hx1⟩),
    abs_of_nonpos (log_nonpos xa.le hx1)]
  exact neg_le_neg (log_le_log xa hlt)

lemma g_int : IntervalIntegrable g volume 0 1 := by
  apply g_int_left.trans
  have h := g_int_left.comp_sub_left 1
  rw [sub_zero,show (1:ℝ)-2⁻¹=2⁻¹ by norm_num] at h
  simpa only [g_symm] using h.symm

lemma int_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable g volume a b := by
  apply g_int.mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc ha hb

theorem kappa_pos : 0 < κ := exp_pos _

theorem log_kappa : log κ = ∫ x in (0:ℝ)..1, g x := log_exp _

lemma g_half : log κ = 2 * ∫ x in (0:ℝ)..2⁻¹, g x := by
  have e := integral_comp_sub_left (a:=(0:ℝ)) (b:=2⁻¹) g 1
  simp only [g_symm,sub_zero,show (1:ℝ)-2⁻¹=2⁻¹ by norm_num] at e
  have h := integral_add_adjacent_intervals g_int_left
    (int_sub (by norm_num) (by norm_num) le_rfl)
  rw [log_kappa]
  linarith

theorem kappa_le_one : κ ≤ 1 := by
  apply exp_le_one_iff.mpr
  have h := integral_mono_on (a:=(0:ℝ)) (b:=1) zero_le_one g_int
    (_root_.intervalIntegrable_const (c:=(0:ℝ))) fun _ hx => g_nonpos hx
  simpa using h

end E84
