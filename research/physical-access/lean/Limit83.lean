import Lower83

/-!
Take limits along arbitrary filters. The sole growth assumptions are
N → ∞ and b → ∞. K need only be eventually positive. In particular,
K may remain one, oscillate, or grow at an arbitrary relative rate.
-/

noncomputable section
open Real Filter Topology

namespace E83.Limit

variable {α : Type*} {F : Filter α} {ρ : ℝ} {N K b G : α → ℕ}

theorem dimension_tendsto (hN : Tendsto N F atTop) :
    Tendsto (fun i => (Nat.log 2 (N i) : ℝ)) F atTop := by
  have hn : Tendsto (fun i => Nat.log 2 (N i)) F atTop := by
    refine tendsto_atTop.mpr ?_
    intro m
    filter_upwards [hN.eventually (eventually_ge_atTop (2 ^ m))] with i hi
    exact Nat.le_log_of_pow_le (by decide) hi
  exact tendsto_natCast_atTop_atTop.comp hn

theorem factor_tendsto (hN : Tendsto N F atTop) (hb : Tendsto b F atTop) (ρ : ℝ) :
    Tendsto (fun i => factor (N i) (b i) ρ) F (𝓝 ρ) := by
  have hp : Tendsto (fun i => (2 : ℝ) ^ b i) F atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hb
  have hd := (dimension_tendsto hN).inv_tendsto_atTop
  simpa only [factor, add_zero] using
    ((tendsto_const_nhds (x := ρ)).add hd).add hp.inv_tendsto_atTop

theorem target_tendsto (hr : 0 < ρ) (hr' : ρ < 1)
    (hN : Tendsto N F atTop) (hb : Tendsto b F atTop) (hK : ∀ᶠ i in F, 0 < K i) :
    Tendsto (fun i => target (N i) (K i) (b i) ρ) F atTop := by
  have ha := rate_pos hr hr'
  have hn : Tendsto (fun i => (N i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hN
  have hbt : Tendsto (fun i => (b i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hb
  have hl := tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)
  have he : Tendsto (fun i => extra (N i)) F atTop := hl.comp (hl.comp hn)
  refine tendsto_atTop.mpr ?_
  intro m
  filter_upwards [hbt.eventually (eventually_ge_atTop m), he.eventually (eventually_ge_atTop m),
    hK] with i hi hi' hk
  have hk' : (1 : ℝ) ≤ K i := by exact_mod_cast hk
  exact le_min (hi.trans (le_mul_of_one_le_left (by positivity) hk'))
    (hi'.trans (le_add_of_nonneg_left (by positivity)))

theorem lower_error_zero (hr : 0 < ρ) (hr' : ρ < 1)
    (hN : Tendsto N F atTop) (hb : Tendsto b F atTop) (hK : ∀ᶠ i in F, 0 < K i) :
    Tendsto (fun i => lowerError (N i) (K i) (b i) ρ) F (𝓝 0) := by
  have ht := target_tendsto hr hr' hN hb hK
  have hbt : Tendsto (fun i => (b i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hb
  have h1 := (tendsto_const_nhds (x := loss ρ + rate ρ)).div_atTop ht
  have h2 := (tendsto_const_nhds (x := rate ρ)).div_atTop hbt
  have hp : Tendsto (fun i => logb 2 (factor (N i) (b i) ρ)) F (𝓝 (logb 2 ρ)) :=
    (continuousAt_logb hr.ne').tendsto.comp (factor_tendsto hN hb ρ)
  have h3 := ((tendsto_const_nhds (x := rate ρ)).add hp).div_const (rate ρ)
  simpa only [lowerError, rate, logb_inv, neg_add_cancel, zero_div, add_zero] using
    (h1.add h2).add h3

theorem upper_error_zero (hr : 0 < ρ) (hr' : ρ < 1)
    (hN : Tendsto N F atTop) (hb : Tendsto b F atTop) (hK : ∀ᶠ i in F, 0 < K i) :
    Tendsto (fun i => upperError (N i) (K i) (b i) ρ) F (𝓝 0) := by
  have ht := target_tendsto hr hr' hN hb hK
  have hlog : Tendsto (fun i => log (target (N i) (K i) (b i) ρ) /
      target (N i) (K i) (b i) ρ) F (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h1 : Tendsto (fun i => logb 2 (target (N i) (K i) (b i) ρ) /
      target (N i) (K i) (b i) ρ) F (𝓝 0) := by
    have hdiv := hlog.div_const (log 2)
    rw [zero_div] at hdiv
    apply hdiv.congr'
    filter_upwards with i
    exact div_right_comm _ _ _
  have h2 := (tendsto_const_nhds (x := 3 - logb 2 (rate ρ))).div_atTop ht
  simpa only [upperError, add_zero] using h1.add h2

/-- The finite numerical interface implies the full leading term.
The protocol-specific instance supplies these three bounds. -/
theorem from_finite (hr : 0 < ρ) (hr' : ρ < 1)
    (hN : Tendsto N F atTop) (hb : Tendsto b F atTop) (hK : ∀ᶠ i in F, 0 < K i)
    (full : ∀ᶠ i in F, G i ≤ K i * b i)
    (upper : ∀ᶠ i in F, PlanUpper (N i) (K i) (G i) ρ)
    (lower : ∀ᶠ i in F, FamilyLower (N i) (K i) (b i) (G i) ρ) :
    Tendsto (fun i => (G i : ℝ) / target (N i) (K i) (b i) ρ) F (𝓝 1) := by
  have hbt : Tendsto (fun i => (b i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hb
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub (lower_error_zero hr hr' hN hb hK)
  have hhigh := (tendsto_const_nhds (x := (1 : ℝ))).add (upper_error_zero hr hr' hN hb hK)
  rw [sub_zero] at hlow
  rw [add_zero] at hhigh
  have estimates : ∀ᶠ i in F,
      1 - lowerError (N i) (K i) (b i) ρ ≤ (G i : ℝ) / target (N i) (K i) (b i) ρ ∧
        (G i : ℝ) / target (N i) (K i) (b i) ρ ≤ 1 + upperError (N i) (K i) (b i) ρ := by
    filter_upwards [hN.eventually (eventually_ge_atTop 2), hK,
      hbt.eventually (eventually_ge_atTop (rate ρ)), full, upper, lower]
      with i hn hk hbi hf hu hl
    exact ratio_bounds hr hr' hn hk hbi hf hu hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (estimates.mono fun _ h => h.1) (estimates.mono fun _ h => h.2)

end E83.Limit

#print axioms E83.Limit.dimension_tendsto
#print axioms E83.Limit.factor_tendsto
#print axioms E83.Limit.target_tendsto
#print axioms E83.Limit.lower_error_zero
#print axioms E83.Limit.upper_error_zero
#print axioms E83.Limit.from_finite
