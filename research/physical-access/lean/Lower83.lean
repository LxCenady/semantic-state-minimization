import Quant83

/-!
From the integer obstruction for every split to a uniform lower estimate.
No limiting duality argument is needed. We instantiate the supplied
layout family and use a common split for the two possible main terms.
-/

noncomputable section
open Real

namespace E83.Limit

variable {N K b G : ℕ} {ρ : ℝ}

/-- Take logarithms of the cross-multiplied finite obstruction. -/
theorem split_log {H A B s e : ℕ} {p : ℝ} (hh : 0 < H) (ha : 0 < A) (hb : 0 < B)
    (hp : 0 < p) (ratio : (B : ℝ) ≤ (A : ℝ) * p)
    (bound : min H ((2 ^ b) ^ s) * A ^ e ≤ 2 ^ G * B ^ e) :
    min (logb 2 H) ((s : ℝ) * b) - (e : ℝ) * logb 2 p ≤ G := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  let u := min H ((2 ^ b) ^ s)
  have hu : 0 < u := lt_min hh (by positivity)
  have cast : (u : ℝ) * (A : ℝ) ^ e ≤ (2 : ℝ) ^ G * (B : ℝ) ^ e := by
    exact_mod_cast bound
  have logs := logb_le_logb_of_le htwo (by positivity) cast
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, logb_pow, logb_self_eq_one htwo, mul_one] at logs
  have rb := logb_le_logb_of_le htwo (by positivity) ratio
  rw [logb_mul (by positivity) hp.ne'] at rb
  have err := mul_le_mul_of_nonneg_left rb (show (0 : ℝ) ≤ e by positivity)
  have mu : min (logb 2 H) ((s : ℝ) * b) ≤ logb 2 u := by
    unfold u
    rcases min_choice H ((2 ^ b) ^ s) with he | he
    · rw [he]
      exact min_le_left _ _
    · rw [he, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_pow,
        logb_self_eq_one htwo, mul_one]
      exact min_le_right _ _
  linarith

/-- Rounding the incidence and allowing one missed reply add at most
1/D + 2^(-b) to the target success factor. -/
theorem factor_bound {D l : ℕ} (hd : 0 < D) (hl : (l : ℝ) ≤ ρ * D + 1) (b : ℕ) :
    ((D + (2 ^ b - 1) * l : ℕ) : ℝ) ≤
      ((2 ^ b * D : ℕ) : ℝ) * (ρ + (D : ℝ)⁻¹ + ((2 : ℝ) ^ b)⁻¹) := by
  calc
    _ ≤ (D : ℝ) + (2 : ℝ) ^ b * l := by
      exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right l (Nat.sub_le (2 ^ b) 1)) D
    _ ≤ (D : ℝ) + (2 : ℝ) ^ b * (ρ * D + 1) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _
    _ = _ := by
      push_cast
      have hx : (0 : ℝ) < D := by positivity
      field_simp
      ring

theorem factor_ge (N b : ℕ) (ρ : ℝ) : ρ ≤ factor N b ρ := by
  unfold factor
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- The hard layout's integer hitting number is at least a constant
times log₂ N. The constant only depends on the fixed coverage floor. -/
theorem hitting_log (hr' : ρ < 1) (hN : 2 ≤ N)
    {l : ℕ} (hl : l ≤ Nat.log 2 N) (hc : (l : ℝ) ≤ ρ * Nat.log 2 N + 1) :
    extra N - loss ρ ≤ logb 2 ((Nat.log 2 N - l + 1 : ℕ) : ℝ) := by
  obtain ⟨h, h', h''⟩ := log_floor hN
  have hp : 0 < logb 2 N := by linarith
  have hq : 0 < (1 - ρ) / 2 := by linarith
  have before : logb 2 N * ((1 - ρ) / 2) ≤ ((Nat.log 2 N - l + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hl, Nat.cast_one]
    have key := mul_le_mul_of_nonneg_right
      (show logb 2 N ≤ 2 * (Nat.log 2 N : ℝ) by linarith) hq.le
    linarith
  have after := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) before
  rw [logb_mul hp.ne' hq.ne'] at after
  unfold extra loss
  rw [sub_neg_eq_add]
  exact after

theorem split_estimate (hr : 0 < ρ) (hr' : ρ < 1) (hN : 2 ≤ N)
    (lower : FamilyLower N K b G ρ) (s : ℕ) (hs : s ≤ K) :
    min (extra N - loss ρ) ((s : ℝ) * b) -
      ((K : ℝ) - s) * logb 2 (factor N b ρ) ≤ G := by
  let D := Nat.log 2 N
  let l := ⌈ρ * D⌉₊
  have hd : 0 < D := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hle : l ≤ D := Nat.ceil_le.mpr (by
    have h := mul_le_mul_of_nonneg_right hr'.le (show 0 ≤ (D : ℝ) by positivity)
    rwa [one_mul] at h)
  have hu : (l : ℝ) ≤ ρ * D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have raw := lower D l s hd hl hle (Nat.pow_log_le_self 2 (by omega)) (Nat.le_ceil _) hs
  have hp : 0 < factor N b ρ := lt_of_lt_of_le hr (factor_ge N b ρ)
  have val := split_log (Nat.succ_pos _) (by positivity) (by positivity) hp
    (factor_bound hd hu b) raw
  rw [Nat.cast_sub hs] at val
  exact le_trans (sub_le_sub (min_le_min (hitting_log hr' hN hle hu) le_rfl) le_rfl) val

/-- One choice of split works whether the minimum is due to the reply
budget or the plan budget. The excess over T/b is less than one. -/
theorem lower_estimate (hr : 0 < ρ) (hr' : ρ < 1) (hN : 2 ≤ N) (hb : 0 < b)
    (lower : FamilyLower N K b G ρ) :
    target N K b ρ - (loss ρ + rate ρ) - target N K b ρ / b * rate ρ -
      (K : ℝ) * (rate ρ + logb 2 (factor N b ρ)) ≤ G := by
  let T := target N K b ρ
  let s := ⌈T / b⌉₊
  have ha := rate_pos hr hr'
  have hbp : (0 : ℝ) < b := by positivity
  have hT : 0 ≤ T :=
    le_min (by positivity) (add_nonneg (by positivity) (extra_nonneg hN))
  have hs : s ≤ K := Nat.ceil_le.mpr ((div_le_iff₀ hbp).mpr (min_le_left _ _))
  have hts : T ≤ (s : ℝ) * b := (div_le_iff₀ hbp).mp (Nat.le_ceil _)
  have round : (s : ℝ) * rate ρ ≤ (T / b + 1) * rate ρ :=
    mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hT hbp.le)).le ha.le
  have hmin : T - (K : ℝ) * rate ρ - loss ρ ≤ min (extra N - loss ρ) ((s : ℝ) * b) := by
    have hle : T ≤ K * rate ρ + extra N := min_le_right _ _
    have hx := loss_pos hr hr'
    have hy : 0 ≤ (K : ℝ) * rate ρ := by positivity
    exact le_min (by linarith) (by linarith)
  have ldiff := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr (factor_ge N b ρ)
  have diff : 0 ≤ rate ρ + logb 2 (factor N b ρ) := by
    rw [rate, logb_inv]
    linarith
  have small := mul_nonneg (show (0 : ℝ) ≤ s by positivity) diff
  have split := split_estimate hr hr' hN lower s hs
  change T - (loss ρ + rate ρ) - T / b * rate ρ -
    (K : ℝ) * (rate ρ + logb 2 (factor N b ρ)) ≤ G
  linarith

def lowerError (N K b : ℕ) (ρ : ℝ) : ℝ :=
  (loss ρ + rate ρ) / target N K b ρ + rate ρ / b +
    (rate ρ + logb 2 (factor N b ρ)) / rate ρ

def upperError (N K b : ℕ) (ρ : ℝ) : ℝ :=
  logb 2 (target N K b ρ) / target N K b ρ +
    (3 - logb 2 (rate ρ)) / target N K b ρ

/-- Explicit relative errors, uniform over every positive integer K. -/
theorem ratio_bounds (hr : 0 < ρ) (hr' : ρ < 1) (hN : 2 ≤ N) (hK : 0 < K)
    (hb : rate ρ ≤ b) (full : G ≤ K * b) (upper : PlanUpper N K G ρ)
    (lower : FamilyLower N K b G ρ) :
    1 - lowerError N K b ρ ≤ (G : ℝ) / target N K b ρ ∧
      (G : ℝ) / target N K b ρ ≤ 1 + upperError N K b ρ := by
  have ha := rate_pos hr hr'
  have hbt : 0 < b := by exact_mod_cast ha.trans_le hb
  have hkt := target_ge (K := K) hN hb
  have ht : 0 < target N K b ρ := lt_of_lt_of_le (by positivity) hkt
  constructor
  · have low := lower_estimate hr hr' hN hbt lower
    have diff : 0 ≤ rate ρ + logb 2 (factor N b ρ) := by
      rw [rate, logb_inv]
      linarith [logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hr (factor_ge N b ρ)]
    have mult : (K : ℝ) * (rate ρ + logb 2 (factor N b ρ)) ≤
        (rate ρ + logb 2 (factor N b ρ)) / rate ρ * target N K b ρ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hkt (div_nonneg diff ha.le))
      rw [mul_comm (K : ℝ) (rate ρ), ← mul_assoc, div_mul_cancel₀ _ ha.ne', mul_comm]
    rw [le_div_iff₀ ht, lowerError, sub_mul, one_mul, add_mul, add_mul,
      div_mul_cancel₀ _ ht.ne']
    rw [show rate ρ / b * target N K b ρ = target N K b ρ / b * rate ρ by ring]
    linarith
  · have high := upper_estimate hr hr' hN hK hb full upper
    rw [div_le_iff₀ ht, upperError, add_mul, one_mul, add_mul,
      div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne']
    linarith

end E83.Limit

#print axioms E83.Limit.split_log
#print axioms E83.Limit.factor_bound
#print axioms E83.Limit.factor_ge
#print axioms E83.Limit.hitting_log
#print axioms E83.Limit.split_estimate
#print axioms E83.Limit.lower_estimate
#print axioms E83.Limit.ratio_bounds
