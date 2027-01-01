import E84Sparse
import E84ArcGap

/-! The right side of ADKY Theorem 1.3 after converting the base-two
log-density back to the density scale. Their variational optimum is not
being compared against itself. We compare the published explicit formula. -/
open Real Filter Topology
noncomputable section
namespace E84.Arc

def stepK (σ : ℝ) := (↑⌊1/σ⌋₊ : ℝ)
def weight (σ : ℝ) := stepK σ * (stepK σ+1)*σ - stepK σ
def interp (σ : ℝ) := exp (-(weight σ * log (stepK σ) +
  (1-weight σ)*log (stepK σ+1)))
def explicit (σ : ℝ) := interp σ * exp (I*(1-σ)*log 2)

lemma floor_bounds {σ : ℝ} (hp : 0<σ) (hu : σ<1) :
    0<stepK σ ∧ stepK σ*σ ≤ 1 ∧ 1≤(stepK σ+1)*σ ∧
    0≤weight σ ∧ weight σ≤1 := by
  have h1 : 1≤stepK σ := by
    unfold stepK
    exact_mod_cast (Nat.one_le_floor_iff (1/σ)).mpr ((one_le_div hp).mpr hu.le)
  have hl : stepK σ*σ≤1 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hr : 1≤(stepK σ+1)*σ := ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (1/σ))).le
  have hs : 0<stepK σ := zero_lt_one.trans_le h1
  refine ⟨hs,hl,hr,?_,?_⟩
  · rw [weight,mul_assoc]
    exact sub_nonneg.mpr (le_mul_of_one_le_right hs.le hr)
  · unfold weight
    linarith only [mul_le_mul_of_nonneg_right hl (show 0≤stepK σ+1 by positivity)]

lemma bracket {σ : ℝ} (hp : 0<σ) (hu : σ<1) :
    1/(1+σ) ≤ interp σ/σ ∧ interp σ/σ ≤ 1/(1-σ) := by
  obtain ⟨h,hl,hr,hw,hw'⟩ := floor_bounds hp hu
  have h2 := log_le_log h (show stepK σ≤stepK σ+1 by linarith)
  have hh : 0<stepK σ+1 := by positivity
  constructor
  · have h3 : 1/(stepK σ+1) ≤ interp σ := by
      rw [interp,one_div,show (stepK σ+1)⁻¹=exp (-log (stepK σ+1)) by rw [exp_neg,exp_log hh],exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left h2 hw]
    rw [le_div_iff₀ hp]
    apply le_trans _ h3
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hh]
    linarith only [hl]
  · have h3 : interp σ ≤ 1/stepK σ := by
      rw [interp,one_div,show (stepK σ)⁻¹=exp (-log (stepK σ)) by rw [exp_neg,exp_log h],exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hw')]
    apply (div_le_div_of_nonneg_right h3 hp.le).trans
    rw [div_div]
    apply one_div_le_one_div_of_le (sub_pos.mpr hu)
    linarith only [hr]

lemma interp_limit : Tendsto (fun σ : ℝ => interp σ/σ) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h0 : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0<σ := self_mem_nhdsWithin
  have hb := ((hid.eventually_lt_const zero_lt_one).and h0).mono
    (fun _ p => bracket p.2 p.1)
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).div (hid.const_add 1) (by norm_num)
  have hr := (tendsto_const_nhds (x:=(1:ℝ))).div (hid.const_sub 1) (by norm_num)
  simp only [add_zero,sub_zero,div_one] at hl hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

theorem explicit_limit :
    Tendsto (fun σ : ℝ => explicit σ/σ) (𝓝[>] 0) (𝓝 (exp (I*log 2))) := by
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := interp_limit.mul (((hid.const_sub 1).const_mul I).mul_const (log 2)).rexp
  rw [sub_zero,mul_one,one_mul] at h
  exact h.congr' <| Eventually.of_forall fun σ => by simp only [explicit]; ring

theorem eventually_strict :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, explicit σ < Sparse.best σ := by
  obtain ⟨a,ha,hb⟩ := exists_between slope_gap
  filter_upwards [explicit_limit.eventually_lt_const ha,
      Sparse.sparse_limit.eventually_const_lt hb,self_mem_nhdsWithin] with σ h1 h2 h3
  exact (div_lt_div_iff_of_pos_right (show 0<σ from h3)).mp (h1.trans h2)
end E84.Arc
