import E84Price
import E84Design
open Real Filter Topology
noncomputable section
namespace E84

variable {S : ℕ → ℕ} {a : ℝ} {d : ℕ}

/-- A single explicit finite offset distribution bounds the joint limsup. -/
theorem shape_upper (r : Shape d) (hm : Tendsto (scale S) atTop atTop)
    (h0 : Tendsto (rate S) atTop (𝓝 0)) (ha : r.C*exp (-r.A) < a) :
    ∀ᶠ n in atTop, scaledOpt S n < a := by
  have he : exp (-r.A) < a/r.C := (lt_div_iff₀' r.C_pos).mpr ha
  obtain ⟨c,hl,hu⟩ := exists_between he
  have hc := (exp_pos _).trans hl
  have hn : log (1/c)-r.A<0 := by
    rw [one_div,log_inv]
    linarith only [(lt_log_iff_exp_lt hc).mpr hl]
  let w := width S r.denom c
  have hw : ∀ n,0<w n := width_pos _ r.den _
  have ht : Tendsto (fun n => rate S n*w n) atTop (𝓝 c) := rounded_width hc r.den h0
  have hp := price_limit r hm h0 hw hc ht
  have hb := (ht.mul_const r.C).add h0
  rw [add_zero] at hb
  filter_upwards [(tendsto_order.mp hp).2 0 hn,
    (tendsto_order.mp hb).2 a ((lt_div_iff₀ r.C_pos).mp hu),
    eventually_gt_atTop 0] with n hP hB hN
  have hs : r.price (rows (w n) n) (w n) ≤ S n*log 2 := by
    have hN' : (0:ℝ)<n := by exact_mod_cast hN
    exact le_of_lt (sub_neg.mp (by simpa using (div_lt_iff₀ hN').mp hP))
  have had := r.achievable (Nat.succ_pos _) (hw n) (width_dvd S r.denom c n) hs
  have ho := optimal_le (feasible_mono (pad_lo (n:=n) (hw n)) had)
  have hcost := (Nat.cast_le.mpr ho : (optimal n (S n):ℝ) ≤ ↑⌈(w n:ℝ)*r.C⌉₊).trans
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) r.C_pos.le)).le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcost (rate_nn S n))
    (by rw [mul_add,← mul_assoc,mul_one]; exact hB)

/-- Dense distinct ranks. One fixed state, then an arbitrary single cut.
No source distribution, no error and no running-time promise. The limit
is joint in n and the storage budget S(n); m=2^(S(n)/n). -/
theorem sharp_limit (hm : Tendsto (scale S) atTop atTop)
    (h0 : Tendsto (rate S) atTop (𝓝 0)) : Tendsto (scaledOpt S) atTop (𝓝 κ) := by
  refine tendsto_order.mpr ⟨fun _ ha => asymptotic_converse h0 ha,fun a ha => ?_⟩
  obtain ⟨d,r,hr⟩ := Grid.approach ha
  exact shape_upper r hm h0 hr

end E84
