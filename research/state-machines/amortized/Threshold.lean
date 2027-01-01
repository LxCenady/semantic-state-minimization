import Order
noncomputable section
open Real Filter Topology
namespace FDBlock
def quota (a : ℝ) (b : ℕ) := ⌊(2:ℝ)^(a*b)⌋₊
def curve (a : ℝ) (b : ℕ) := Gamma b (quota a b)

lemma quota_low {a : ℝ} (ha : a ≤ 1) (b : ℕ) : (quota a b : ℝ) ≤ (2:ℝ)^b := by
  apply le_trans (Nat.floor_le (by positivity))
  rw [← Real.rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_of_le_one_left (by positivity) ha

theorem below {a : ℝ} (ha : a ≤ 1) : Tendsto (curve a) atTop (𝓝 0) := by
  have h : Tendsto (fun b : ℕ => 1/(b:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact (gamma_range hb _).1
  · filter_upwards [eventually_gt_atTop 0] with b hb
    apply le_trans (gamma_range hb _).2
    apply le_trans (min_le_right _ _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [u,bitsLog,div_le_one (log_pos (by norm_num : (1:ℝ) < 2))]
    apply log_le_log (by positivity)
    linarith [(div_le_one (by positivity : 0 < (2:ℝ)^b)).mpr (quota_low ha b)]

lemma quota_high {a : ℝ} (ha : 1 < a) (b : ℕ) :
    2^b ≤ quota a b ∧ (a-1)*b ≤ u b (quota a b) ∧ u b (quota a b) ≤ (a-1)*b+1 := by
  let p := (2:ℝ)^(a*b)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hq : 0 < (2:ℝ)^b := by positivity
  have hp : 0 < p := by unfold p; positivity
  have h0 : (2:ℝ)^b ≤ p := by
    rw [← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_left (by positivity) ha.le)
  have h1 : p < (quota a b : ℝ) + 1 := Nat.lt_floor_add_one p
  have h3 : (quota a b : ℝ) ≤ p := Nat.floor_le hp.le
  have h4 : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hp' : log p = a*b*log 2 := log_rpow (by norm_num) _
  refine ⟨Nat.le_floor (by push_cast; exact h0),?_,?_⟩
  · have hh := log_le_log (div_pos hp hq)
      ((div_le_iff₀ hq).mpr (show p ≤ (1+(quota a b : ℝ)/(2:ℝ)^b)*2^b by
        rw [add_mul,div_mul_cancel₀ _ hq.ne'];linarith))
    rw [log_div hp.ne' hq.ne',hp',log_pow] at hh
    rw [u,bitsLog,le_div_iff₀ h2]
    linarith
  · have hh : 1+(quota a b : ℝ)/(2:ℝ)^b ≤ 2*p/2^b := by
      rw [le_div_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne'];linarith
    have hh' := log_le_log (by positivity) hh
    rw [log_div (by positivity) hq.ne',log_mul (by norm_num) hp.ne',hp',log_pow] at hh'
    rw [u,bitsLog,div_le_iff₀ h2]
    linarith

lemma high_bounds {a : ℝ} (ha : 1 < a) {b : ℕ} (hb : 0 < b) :
    min 1 (a-1)/8 - 1/(8*b) ≤ curve a b ∧
    curve a b ≤ 1 - 1 / (a + 1/b) := by
  obtain ⟨hq,hu,hv⟩ := quota_high ha b
  obtain ⟨hl,hh⟩ := theorem_A hb (quota a b)
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [D,if_neg (not_lt.mpr hq),dense,Nat.cast_min] at hl
    apply le_trans _ hl
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),le_min_iff]
    constructor
    · linarith [mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (a-1)) hp.le]
    · linarith [mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (a-1)) hp.le,
        Nat.lt_floor_add_one (u b (quota a b))]
  · have h := overhead_range b (quota a b)
    have ht := h.2.trans hv
    let t := overheadBits b (quota a b)
    have ht0 : 0 ≤ t := h.1
    have ha' : 0 < a := by linarith
    apply le_trans hh
    change t/(b+t) ≤ _
    rw [le_sub_comm,show 1 - t/((b:ℝ)+t) = (b+t-t)/(b+t) by rw [sub_div,div_self (by positivity : (b:ℝ)+t ≠ 0)]]
    rw [add_sub_cancel_right,div_le_div_iff₀ (by positivity) (by positivity),
      mul_add (b:ℝ),mul_one_div,div_self hp.ne']
    unfold t; linarith

theorem above {a : ℝ} (ha : 1 < a) :
    min 1 (a-1)/8 ≤ liminf (curve a) atTop ∧
    liminf (curve a) atTop ≤ limsup (curve a) atTop ∧ limsup (curve a) atTop ≤ 1-1/a := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop (curve a) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact (gamma_range hb _).1
  have hhi : IsBoundedUnder (· ≤ ·) atTop (curve a) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact (gamma_range hb _).2.trans (min_le_left _ _)
  have hi : Tendsto (fun b : ℕ => 1/(b:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun b : ℕ => min 1 (a-1)/8 - 1/(8*b)) atTop (𝓝 (min 1 (a-1)/8)) := by
    have hx : Tendsto (fun b : ℕ => (1/8)/(b:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [div_div,sub_zero] using (tendsto_const_nhds (x := min 1 (a-1)/8)).sub hx
  have ht' : Tendsto (fun b : ℕ => 1 - 1/(a + 1/b)) atTop (𝓝 (1-1/a)) := by
    have hx := (tendsto_const_nhds (x := (1:ℝ))).div (hi.const_add a) (by linarith : a+0 ≠ 0)
    simpa using hx.const_sub 1
  refine ⟨ht.liminf_eq.ge.trans ?_,liminf_le_limsup hhi hlo,le_trans ?_ ht'.limsup_eq.le⟩
  · apply liminf_le_liminf _ ht.isBoundedUnder_ge hhi.isCoboundedUnder_ge
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact (high_bounds ha hb).1
  · apply limsup_le_limsup _ hlo.isCoboundedUnder_le ht'.isBoundedUnder_le
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact (high_bounds ha hb).2
#print axioms below
#print axioms above
end FDBlock
