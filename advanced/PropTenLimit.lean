import PropTenBound
import PropTenInteger

/-! The real-valued lower limit at positive scales tending to zero.
We supply a uniform upper bound as well, so the order-theoretic liminf
is not being used outside its boundedness hypotheses. -/
namespace SSM.Slice
noncomputable section
open scoped Classical Topology
open Filter

theorem positive_scales : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin

theorem scale_limit : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem bins_limit {x : ℝ} (pos : 0 < x) :
    Tendsto (fun δ : ℝ => (bins δ x:ℝ)*δ) (𝓝[>] 0) (𝓝 x) := by
  have up : Tendsto (fun δ : ℝ => x+δ) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add scale_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [positive_scales] with δ h
    exact (div_le_iff₀ h).mp (Nat.le_ceil _)
  · filter_upwards [positive_scales] with δ h
    have lt : (bins δ x:ℝ) < x/δ+1 := Nat.ceil_lt_add_one (div_pos pos h).le
    linarith [(lt_div_iff₀ h).mp (show (bins δ x:ℝ)-1 < x/δ by linarith)]

namespace Rate
variable (r : Rate) {δ : ℝ}

theorem snap_real (p : 0 < δ) :
    (r.snap δ:ℝ) = 2*(bins δ 1:ℝ)*bins δ r.a - (bins δ r.a:ℝ)^2 := by
  have le : (bins δ r.a)^2 ≤ 2*bins δ 1*bins δ r.a := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ ((r.small_bins p).trans (by omega))
  rw [snap,Nat.cast_sub le]
  push_cast
  rfl

theorem snap_limit : Tendsto (fun δ => (r.snap δ:ℝ)*δ^2) (𝓝[>] 0) (𝓝 r.base) := by
  have l := bins_limit r.pos
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul (bins_limit one_pos)).mul l
  have sub := h.sub (l.pow 2)
  rw [mul_one] at sub
  refine sub.congr' ?_
  filter_upwards [positive_scales] with δ p
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,r.snap_real p]
  ring

def ratio (δ : ℝ) := (r.online δ:ℝ) / r.snap δ

theorem rough_bound (p : 0 < δ) (sm : δ ≤ 1) :
    (r.online δ:ℝ)*δ^2 ≤ (2/(1-r.a)+1)^2 := by
  let h := (1-r.a)*(δ/2)
  have pos := sub_pos.mpr r.small
  have hp : 0 < h := mul_pos pos (half_pos p)
  have bound := r.online_le_card _ (r.rough_ok p)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at bound
  have b : (r.online δ:ℝ) ≤ ((⌊1/h⌋₊:ℝ)+1)^2 := by exact_mod_cast bound
  refine (mul_le_mul_of_nonneg_right b (sq_nonneg δ)).trans ?_
  rw [← mul_pow]
  have fact : (1/h)*δ = 2/(1-r.a) := by
    unfold h
    field_simp [p.ne',pos.ne']
    ring
  have est := mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos one_pos hp).le) p.le
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem ratio_bounded : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) r.ratio := by
  let b := (2/(1-r.a)+1)^2
  have l := half_lt_self r.base_pos
  refine isBoundedUnder_of_eventually_le (a:=b/(r.base/2)) ?_
  filter_upwards [positive_scales,scale_limit.eventually_lt_const one_pos,
    r.snap_limit.eventually_const_le l] with δ p sm ge
  have hp : (0:ℝ) < r.snap δ := by exact_mod_cast r.snap_pos p
  have h1 : r.base/2 ≤ (r.snap δ:ℝ)*δ^2 := ge
  have h2 : (r.online δ:ℝ)*δ^2 ≤ b := r.rough_bound p sm.le
  rw [ratio]
  apply (div_le_div_iff₀ hp (half_pos r.base_pos)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ b from sq_nonneg _),
    mul_le_mul_of_nonneg_right h2 (half_pos r.base_pos).le]

theorem strict_gap (non : ¬ ∃ b : ℕ, 1/r.a = b) :
    1 < liminf r.ratio (𝓝[>] 0) := by
  obtain ⟨k,u,hk,hu,lt,eq⟩ := r.split_rate non
  let e := r.excess k u
  have he : 0 < e := r.excess_pos hk hu lt
  have hp := r.base_pos
  have hh : r.base < r.base+e/2 := by linarith
  have h : 1 < (r.base+e)/(r.base+e/2) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  refine h.trans_le (le_liminf_of_le r.ratio_bounded.isCoboundedUnder_ge ?_)
  filter_upwards [positive_scales,r.snap_limit.eventually_lt_const hh] with δ p small
  have sn : (0:ℝ) < r.snap δ := by exact_mod_cast r.snap_pos p
  have gt : r.base+e ≤ (r.online δ:ℝ)*δ^2 := r.online_bound p hk hu lt eq
  rw [ratio]
  apply (div_le_div_iff₀ (by linarith : 0 < r.base+e/2) sn).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  have lo : (r.snap δ:ℝ)*δ^2 ≤ r.base+e/2 := small.le
  linarith [mul_le_mul_of_nonneg_right gt (by linarith : 0 ≤ r.base+e/2),
    mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ r.base+e)]

theorem proposition10 :
    ((∃ b : ℕ, 1/r.a = b) → ∀ δ > 0, r.online δ = r.snap δ) ∧
    ((¬ ∃ b : ℕ, 1/r.a = b) → 1 < liminf r.ratio (𝓝[>] 0)) := by
  refine ⟨?_,r.strict_gap⟩
  rintro ⟨b,h⟩ _ p
  exact r.reciprocal p h

end Rate
end
end SSM.Slice
#print axioms SSM.Slice.Rate.snap_limit
#print axioms SSM.Slice.Rate.proposition10
