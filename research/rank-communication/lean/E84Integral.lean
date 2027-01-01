import E84Kappa

open Real MeasureTheory Filter intervalIntegral
noncomputable section
namespace E84

/-- Antiderivative of -x log x, including the continuous endpoint. -/
def ant (x : ℝ) := x * negMulLog x / 2 + x*x/4
lemma int_neg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, negMulLog x) = ant b - ant a := by
  apply integral_eq_sub_of_hasDerivAt_of_le hab
  · exact (((continuous_id'.mul continuous_negMulLog).div_const 2).add
      ((continuous_id'.mul continuous_id').div_const 4)).continuousOn
  · intro x hx
    have hx' : 0 < x := ha.trans_lt hx.1
    have h := (((hasDerivAt_id' x).mul (hasDerivAt_negMulLog hx'.ne')).div_const 2).add
       (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 4)
    convert h using 1
    rw [negMulLog_def]
    ring
  · exact continuous_negMulLog.intervalIntegrable _ _

lemma trap_neg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, negMulLog x) ≤
    (b-a) * ((negMulLog a+negMulLog b)/2 + (b-a)/4) := by
  rw [int_neg ha hab,ant,ant,negMulLog_def]
  rcases ha.eq_or_lt with h|h
  · subst a
    simp
    linarith
  · have hb := h.trans_le hab
    have e := log_le_sub_one_of_pos (div_pos h hb)
    rw [log_div h.ne' hb.ne'] at e
    have hb' := (le_div_iff₀ hb).mp (show log a-log b + 1 ≤ a / b by linarith)
    linarith only [mul_le_mul_of_nonneg_left hb' h.le]

lemma trap_bin {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, binEntropy x) ≤
    (b-a) * ((binEntropy a + binEntropy b)/2 + (b-a)/2) := by
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have he : IntervalIntegrable (fun x => negMulLog (1-x)) volume a b :=
    (continuous_negMulLog.comp (continuous_const.sub continuous_id')).intervalIntegrable _ _
  rw [integral_add (continuous_negMulLog.intervalIntegrable _ _) he,
    integral_comp_sub_left]
  linarith only [trap_neg ha hab,trap_neg (sub_nonneg.mpr hb) (sub_le_sub_left hab 1)]

lemma trap_H {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, H x) ≤ (b-a) * ((H a + H b)/2 + (b-a)/(2*log 2)) := by
  simp only [H]
  rw [intervalIntegral.integral_div]
  apply le_trans (div_le_div_of_nonneg_right (trap_bin ha hab hb) ltwo.le)
  apply le_of_eq
  field_simp [ltwo.ne']
  ring

/-- A tangent inequality retaining exact endpoint information.
The interval may have zero length. -/
theorem log_cell {a b w : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hw : 0 < w) :
    (∫ x in a..b, g x) + negMulLog (b-a) ≤
      -(b-a)*log w - (b-a) + w*((H a+H b)/2 + (b-a)/(2*log 2)) := by
  rcases hab.eq_or_lt with he | h
  · subst b
    simpa using mul_nonneg hw.le (H_nonneg ⟨ha,hb⟩)
  have hd := sub_pos.mpr h
  have hcomp : ∀ x ∈ Set.Ioo a b, g x ≤
      H x * (w/(b-a)) - (1 + log w - log (b-a)) := by
    intro x hx
    have hx' := H_pos (x:=x) ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
    have he := log_le_sub_one_of_pos (mul_pos hx' (div_pos hw hd))
    rw [log_mul hx'.ne' (div_pos hw hd).ne', log_div hw.ne' hd.ne'] at he
    unfold g
    linarith
  have h1 := (cont_H.intervalIntegrable (μ:=volume) a b).mul_const (w/(b-a))
  have h2 : IntervalIntegrable (fun _ => 1 + log w - log (b-a)) volume a b :=
    _root_.intervalIntegrable_const
  have hi := integral_mono_on_of_le_Ioo hab (int_sub ha hab hb) (h1.sub h2) hcomp
  rw [integral_sub h1 h2,intervalIntegral.integral_mul_const,intervalIntegral.integral_const,smul_eq_mul] at hi
  have ht := mul_le_mul_of_nonneg_right (trap_H ha hab hb) (div_pos hw hd).le
  rw [mul_comm (b-a) _,mul_assoc,mul_comm (b-a) (w/(b-a)),div_mul_cancel₀ _ hd.ne'] at ht
  rw [negMulLog_def]
  linarith

end E84
