import E84Kappa

/-! Chord and midpoint certificates including the singular left endpoint. -/
noncomputable section
open Real MeasureTheory intervalIntegral
namespace E84

lemma g_mix {x y r s : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s=1) :
    r*g x + s*g y ≤ g (r*x+s*y) := by
  have h1 := H_concave.2 (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hr hs he
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (H_pos hx) (H_pos hy) hr hs he
  simp only [smul_eq_mul] at h1 h2
  refine h2.trans (log_le_log ?_ h1)
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add,show s=1 by linarith,one_mul]
    exact H_pos hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h (H_pos hx)) (mul_nonneg hs (H_pos hy).le)

lemma chord_pair {a b x : ℝ} (ha : 0 < a) (hb : b < 1) (hx : x ∈ Set.Ioo a b) :
    g a + g b ≤ g x + g (a+b-x) := by
  have hab := hx.1.trans hx.2
  have ha' : a ∈ Set.Ioo (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
  have hb' : b ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans hab,hb⟩
  let r := (b-x)/(b-a)
  have hba := sub_pos.mpr hab
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx.2.le) hba.le
  have hs : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hba).mpr (by linarith [hx.1]))
  have h1 := g_mix ha' hb' hr hs (by ring)
  have h2 := g_mix hb' ha' hr hs (by ring)
  have h3 : r*a+(1-r)*b=x := by unfold r; field_simp; ring
  rw [h3] at h1
  rw [show r*b+(1-r)*a=a+b-x by linarith only [h3]] at h2
  linarith

lemma pair_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x => g x + g (a+b-x)) volume a b ∧
    (∫ x in a..b, g x + g (a+b-x)) = 2 * ∫ x in a..b, g x := by
  have h := E84.int_sub ha hab hb
  have hs := h.comp_sub_left (a+b)
  rw [add_sub_cancel_left,add_sub_cancel_right] at hs
  refine ⟨h.add hs.symm, ?_⟩
  rw [integral_add h hs.symm,integral_comp_sub_left,add_sub_cancel_left,add_sub_cancel_right,two_mul]

theorem chord {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (b-a)*(g a + g b) ≤ 2 * ∫ x in a..b, g x := by
  obtain ⟨h1,h2⟩ := pair_int ha.le hab hb.le
  have h := integral_mono_on_of_le_Ioo hab
    (_root_.intervalIntegrable_const (c:=g a + g b)) h1 (fun _ hx => chord_pair ha hb hx)
  rw [intervalIntegral.integral_const,smul_eq_mul,h2] at h
  exact h

theorem midpoint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, g x) ≤ (b-a)*g ((a+b)/2) := by
  obtain ⟨h1,h2⟩ := pair_int ha hab hb
  have hc : ∀ x ∈ Set.Ioo a b, g x + g (a+b-x) ≤ 2*g ((a+b)/2) := by
    intro x hx
    have ha' : x ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
    have hb' : a+b-x ∈ Set.Ioo (0:ℝ) 1 := by
      constructor <;> linarith [hx.1,hx.2]
    have h := g_mix (r:=1/2) (s:=1/2) ha' hb' (by norm_num) (by norm_num) (by norm_num)
    rw [show 1/2*x+1/2*(a+b-x)=(a+b)/2 by ring] at h
    linarith
  have h := integral_mono_on_of_le_Ioo hab h1 _root_.intervalIntegrable_const hc
  rw [intervalIntegral.integral_const,smul_eq_mul,h2] at h
  linarith

theorem first_cell {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    b*(g b-1) ≤ ∫ x in (0:ℝ)..b, g x := by
  have hc : ∀ x ∈ Set.Ioo (0:ℝ) b, log x + (g b-log b) ≤ g x := by
    intro x hx
    have hh := H_pos (x:=b) ⟨hb,hb'⟩
    have h := log_le_log (mul_pos (div_pos hx.1 hb) hh) (H_chord hb hb'.le hx.1.le hx.2.le)
    rw [log_mul (div_pos hx.1 hb).ne' hh.ne',log_div hx.1.ne' hb.ne'] at h
    unfold g
    linarith only [h]
  have h := integral_mono_on_of_le_Ioo hb.le (intervalIntegrable_log'.add
    _root_.intervalIntegrable_const) (E84.int_sub le_rfl hb.le hb'.le) hc
  rw [integral_add intervalIntegrable_log' _root_.intervalIntegrable_const,integral_log_from_zero,
    intervalIntegral.integral_const,smul_eq_mul] at h
  linarith
end E84
