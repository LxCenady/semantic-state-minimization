import E84Arc
import E84Risk
open Real Filter Topology Set MeasureTheory intervalIntegral
noncomputable section
namespace E84.Arc

def Phi (r : ℝ) := (1+r)*H (1/(1+r))
def flow (x : ℝ) := Phi (deriv branch x)
def I := ∫ x in (2⁻¹:ℝ)..1, flow x

lemma ceiling {r : ℝ} (hr : 0<r) : ‖Phi r‖ ≤ 1+r := by
  have hm : 1/(1+r) ∈ Icc (0:ℝ) 1 := ⟨by positivity,one_div_le_one_div_of_le
    (by norm_num) (le_add_of_nonneg_right hr.le) |>.trans (by norm_num)⟩
  rw [Phi,Real.norm_of_nonneg (mul_nonneg (by positivity) (H_nonneg hm))]
  exact mul_le_of_le_one_right (by positivity) (H_le _)

lemma line {r p : ℝ} (hr : 0<r) (hp : 0<p) (hp' : p<1) :
    Phi r ≤ -log p/log 2 + (-log (1-p)/log 2)*r := by
  have h : 0 < 1+r := by positivity
  have b : 0 < 1-1/(1+r) := sub_pos.mpr ((div_lt_iff₀ h).mpr (by linarith))
  have ha := penny (one_div_pos.mpr h) hp
  have hb := penny b (sub_pos.mpr hp')
  have he : binEntropy (1/(1+r)) ≤ 1/(1+r)*(-log p) + (1-1/(1+r))*(-log (1-p)) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith only [ha,hb]
  rw [Phi,H]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he ltwo.le) h.le).trans
  exact le_of_eq (by have := ltwo; field_simp; ring)

variable {a b : ℝ}

lemma inner (ha : 2⁻¹≤a) (hb : b≤1) {x : ℝ} (hx : x ∈ Ioo a b) :
    x ∈ Ioo (2⁻¹:ℝ) 1 := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩

lemma derivative_int (ha : 2⁻¹≤a) (hb : b≤1) (hab : a≤b) :
    IntervalIntegrable (deriv branch) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (integrableOn_deriv_of_nonneg (branch_cont.mono (Icc_subset_Icc ha hb))
      (fun _ h => (interior (inner ha hb h)).1)
      (fun _ h => (interior (inner ha hb h)).2.le))

lemma flow_int (ha : 2⁻¹≤a) (hb : b≤1) (hab : a≤b) :
    IntervalIntegrable flow volume a b := by
  have h : IntervalIntegrable (fun x => 1+deriv branch x) volume a b :=
    intervalIntegrable_const.add (derivative_int ha hb hab)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at h ⊢
  have hm : Measurable (fun x => 1+deriv branch x) :=
    measurable_const.add (measurable_deriv branch)
  have hm' : Measurable flow :=
    hm.mul (cont_H.measurable.comp (measurable_const.div hm))
  refine Integrable.mono' h hm'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=b))]
    with x hx
  exact ceiling (interior (inner ha hb hx)).2

def area (x : ℝ) := ∫ u in (2⁻¹:ℝ)..x, flow u

theorem bound_segment (ha : 2⁻¹≤a) (hb : b≤1) (hab : a≤b)
    {p A B : ℝ} (hp : 0<p) (hp' : p<1)
    (hA : -log p/log 2 ≤ A) (hB : -log (1-p)/log 2 ≤ B) :
    area b - area a ≤ (b-a)*A+B*(branch b-branch a) := by
  have hd := derivative_int ha hb hab
  have h1 := flow_int (a:=2⁻¹) le_rfl (hab.trans hb) ha
  have h2 := flow_int ha hb hab
  have he : area b - area a = ∫ u in a..b,flow u :=
    sub_eq_iff_eq_add.mpr ((integral_add_adjacent_intervals h1 h2).symm.trans (add_comm _ _))
  rw [he]
  have hc : IntervalIntegrable (fun _ => A) volume a b := intervalIntegrable_const
  apply (integral_mono_on_of_le_Ioo hab h2 (hc.add (hd.const_mul B)) ?_).trans
  · rw [intervalIntegral.integral_add hc (hd.const_mul B), intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_const_mul,
      integral_eq_sub_of_hasDerivAt_of_le hab (branch_cont.mono (Icc_subset_Icc ha hb))
        (fun _ hx => (interior (inner ha hb hx)).1) hd]
  · intro x hx
    have h := (interior (inner ha hb hx)).2
    exact (line h hp hp').trans (add_le_add hA (mul_le_mul_of_nonneg_right hB h.le))

end E84.Arc
