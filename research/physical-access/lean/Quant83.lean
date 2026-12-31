import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Explicit numerical consequences of three finite bounds on the gap G.

Use D = floor(log₂ N) and round ρD up to obtain a difficult layout.
If T is the target minimum, one split s = ceil(T / b) suffices for all
relative growth rates. Its rounding loss is controlled relative to T.
All logarithms appearing in the target and estimates are base two.
-/

noncomputable section
open Real

namespace E83.Limit

def rate (ρ : ℝ) : ℝ := logb 2 ρ⁻¹

def extra (N : ℕ) : ℝ := logb 2 (logb 2 N)

def target (N K b : ℕ) (ρ : ℝ) : ℝ :=
  min ((K : ℝ) * b) ((K : ℝ) * rate ρ + extra N)

def loss (ρ : ℝ) : ℝ := -logb 2 ((1 - ρ) / 2)

/-- An upper bound on the success factor of the rounded layout. -/
def factor (N b : ℕ) (ρ : ℝ) : ℝ :=
  ρ + (Nat.log 2 N : ℝ)⁻¹ + ((2 : ℝ) ^ b)⁻¹

/-- The protocol interface keeps all label counts as natural numbers. -/
def PlanUpper (N K G : ℕ) (ρ : ℝ) : Prop :=
  ∀ t m : ℕ, 0 < t → 0 < m → (1 : ℝ) ≤ (t : ℝ) * ρ ^ K →
    N ^ K < 2 ^ m → G ≤ Nat.clog 2 (t * m)

def FamilyLower (N K b G : ℕ) (ρ : ℝ) : Prop :=
  ∀ D l s : ℕ, 0 < D → 0 < l → l ≤ D → 2 ^ D ≤ N →
    ρ * (D : ℝ) ≤ (l : ℝ) → s ≤ K →
    min (D - l + 1) ((2 ^ b) ^ s) * (2 ^ b * D) ^ (K - s) ≤
      2 ^ G * (D + (2 ^ b - 1) * l) ^ (K - s)

variable {ρ : ℝ} {N K b G : ℕ}

theorem rate_pos (hr : 0 < ρ) (hr' : ρ < 1) : 0 < rate ρ :=
  logb_pos (by norm_num) ((one_lt_inv₀ hr).mpr hr')

theorem loss_pos (hr : 0 < ρ) (hr' : ρ < 1) : 0 < loss ρ := by
  exact neg_pos.mpr (logb_neg (by norm_num) (by linarith) (by linarith))

theorem log_floor (hN : 2 ≤ N) :
    1 ≤ (Nat.log 2 N : ℝ) ∧ (Nat.log 2 N : ℝ) ≤ logb 2 N ∧
      logb 2 N ≤ (Nat.log 2 N : ℝ) + 1 := by
  have first : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N).succ := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have last := logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn hlt
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one, Nat.cast_succ] at last
  exact ⟨by exact_mod_cast first, by simpa using natLog_le_logb N 2, last.le⟩

theorem extra_nonneg (hN : 2 ≤ N) : 0 ≤ extra N := by
  obtain ⟨h, h', _⟩ := log_floor hN
  exact logb_nonneg (by norm_num) (h.trans h')

theorem target_ge (hN : 2 ≤ N) (hb : rate ρ ≤ b) :
    (K : ℝ) * rate ρ ≤ target N K b ρ :=
  le_min (mul_le_mul_of_nonneg_left hb (by positivity))
    (le_add_of_nonneg_right (extra_nonneg hN))

theorem ceil_log (n : ℕ) (hn : 0 < n) :
    (Nat.clog 2 n : ℝ) ≤ logb 2 n + 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have eq : ⌈logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n := by
    simpa using natCeil_logb_natCast 2 n
  rw [← eq]
  exact (Nat.ceil_lt_add_one (logb_nonneg (by norm_num) h)).le

theorem plan_estimate (hr : 0 < ρ) (hr' : ρ < 1) (hN : 2 ≤ N) (hK : 0 < K)
    (upper : PlanUpper N K G ρ) :
    (G : ℝ) ≤ K * rate ρ + extra N + logb 2 K + 3 := by
  let t := ⌈ρ⁻¹ ^ K⌉₊
  let m := K * (Nat.log 2 N + 1)
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have hm : 0 < m := Nat.mul_pos hK (by omega)
  have hcost : (1 : ℝ) ≤ (t : ℝ) * ρ ^ K := by
    have c : (ρ ^ K)⁻¹ ≤ (t : ℝ) := by rw [← inv_pow]; exact Nat.le_ceil _
    exact (inv_mul_cancel₀ (pow_ne_zero K hr.ne')).symm.le.trans
      (mul_le_mul_of_nonneg_right c (by positivity))
  have hsize : N ^ K < 2 ^ m := by
    dsimp only [m]
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) N) hK.ne'
  have hc : (G : ℝ) ≤ Nat.clog 2 (t * m) := by
    exact_mod_cast upper t m ht hm hcost hsize
  have htwo : (1 : ℝ) < 2 := by norm_num
  have tbound : logb 2 t ≤ 1 + K * rate ρ := by
    have hp : 1 ≤ ρ⁻¹ ^ K := one_le_pow₀ ((one_lt_inv₀ hr).mpr hr').le
    have tc : (t : ℝ) < ρ⁻¹ ^ K + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht' := logb_le_logb_of_le htwo (show 0 < (t : ℝ) by positivity)
      (show (t : ℝ) ≤ 2 * ρ⁻¹ ^ K by linarith)
    rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one htwo, logb_pow] at ht'
    exact ht'
  have mbound : logb 2 m ≤ logb 2 K + (1 + extra N) := by
    obtain ⟨h, h', _⟩ := log_floor hN
    have hp : 0 < logb 2 N := by linarith
    have hd := logb_le_logb_of_le htwo
      (show (0 : ℝ) < (Nat.log 2 N : ℝ) + 1 by positivity)
      (show (Nat.log 2 N : ℝ) + 1 ≤ 2 * logb 2 N by linarith)
    rw [logb_mul (by norm_num) hp.ne', logb_self_eq_one htwo] at hd
    dsimp only [m]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, logb_mul (by positivity) (by positivity)]
    exact add_le_add_left hd _
  have h := hc.trans (ceil_log _ (Nat.mul_pos ht hm))
  rw [Nat.cast_mul, logb_mul (by positivity) (by positivity)] at h
  linarith

/-- The finite upper error is controlled by the target alone. -/
theorem upper_estimate (hr : 0 < ρ) (hr' : ρ < 1) (hN : 2 ≤ N) (hK : 0 < K)
    (hb : rate ρ ≤ b) (full : G ≤ K * b) (upper : PlanUpper N K G ρ) :
    (G : ℝ) ≤ target N K b ρ + logb 2 (target N K b ρ) + (3 - logb 2 (rate ρ)) := by
  have ha := rate_pos hr hr'
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < (K : ℝ) * rate ρ by positivity) (target_ge hN hb)
  rw [logb_mul (by positivity) ha.ne'] at hl
  have nlk := logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ K by exact_mod_cast hK)
  have basic : (G : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast full
  have plan := plan_estimate hr hr' hN hK upper
  rcases min_choice ((K : ℝ) * b) ((K : ℝ) * rate ρ + extra N) with h | h
  · change target N K b ρ = _ at h
    linarith
  · change target N K b ρ = _ at h
    linarith

end E83.Limit

#print axioms E83.Limit.rate_pos
#print axioms E83.Limit.loss_pos
#print axioms E83.Limit.log_floor
#print axioms E83.Limit.extra_nonneg
#print axioms E83.Limit.target_ge
#print axioms E83.Limit.ceil_log
#print axioms E83.Limit.plan_estimate
#print axioms E83.Limit.upper_estimate
