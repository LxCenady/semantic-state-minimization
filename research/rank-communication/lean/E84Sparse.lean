import E84Square

/-! Small-size asymptotic of the total-family extremum. Neither the entropy
equivalence of ADKY nor an oracle for optimizing it is assumed. -/
open Finset Filter Topology Real
noncomputable section
namespace E84.Sparse

lemma certificate {c : ℝ} (hc : κ<c) :
    ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), 1/(c+σ) ≤ best σ/σ := by
  have hp := kappa_pos.trans hc
  have hj : Tendsto (fun σ : ℝ => ⌈c/σ⌉₊) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hp)
  have hu := (tendsto_order.mp cost_limit).2 c hc
  filter_upwards [hj.eventually hu,hj.eventually (eventually_gt_atTop 0),
    self_mem_nhdsWithin] with σ he hq hs
  change 0<σ at hs
  let q := ⌈c/σ⌉₊
  change 0<q at hq
  have hr : (0:ℝ)<q := by exact_mod_cast hq
  have hh : c ≤ (q:ℝ)*σ := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have h1 : (q:ℝ)*σ ≤ c+σ := by
    have hb : (q:ℝ)<c/σ+1 := Nat.ceil_lt_add_one (div_pos hp hs).le
    simpa [add_mul,hs.ne'] using (mul_le_mul_of_nonneg_right hb.le hs.le)
  have hl : ((optimal (q^2) (sample (q^2)):ℝ)+log (((q^2:ℕ):ℝ)+1)/log 2)/(↑(q^2:ℕ)) ≤ σ := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<↑(q^2:ℕ))).mpr
    have hh' := (div_lt_iff₀ hr).mp he
    refine hh'.le.trans ((mul_le_mul_of_nonneg_right hh hr.le).trans_eq ?_)
    rw [Nat.cast_pow]
    ring
  have hb := best_lower (pow_pos hq 2) hl
  calc
    _ ≤ 1/((q:ℝ)*σ) := one_div_le_one_div_of_le (by positivity) h1
    _ = 1/(q:ℝ)/σ := (div_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right
      ((one_div_le_one_div_of_le (power_pos _ _) (scale_square hq).1).trans hb) hs.le

/-- Using ADKY's normalization, best σ is D_(2^σ). The slope at zero is
the reciprocal of the worst-case supplement coefficient. -/
theorem sparse_limit : Tendsto (fun σ : ℝ => best σ/σ) (𝓝[>] 0) (𝓝 (1/κ)) := by
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have hs := (tendsto_const_nhds (x:=(1:ℝ))).div (hid.const_add κ) (by simpa using kappa_pos.ne')
    rw [add_zero] at hs
    obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),0<δ from self_mem_nhdsWithin).and
      ((tendsto_order.mp hs).1 a ha)).exists
    have he := (tendsto_const_nhds (x:=(1:ℝ))).div (hid.const_add (κ+δ))
      (show κ+δ+0 ≠ 0 by have := kappa_pos; positivity)
    rw [add_zero] at he
    exact (((tendsto_order.mp he).1 a h).and (certificate
      (show κ<κ+δ from lt_add_of_pos_right κ hδ))).mono (fun _ p => p.1.trans_le p.2)
  · filter_upwards [self_mem_nhdsWithin] with σ hs
    change 0<σ at hs
    have hh := div_le_div_of_nonneg_right (best_upper hs.le) hs.le
    have e : σ/κ/σ=1/κ := by have := kappa_pos; field_simp; ring
    exact (hh.trans_eq e).trans_lt hb

end E84.Sparse
