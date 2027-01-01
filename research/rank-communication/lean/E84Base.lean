import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! Base imports for the private E84 verification. Natural logarithms in the
analytic layer, ceiling binary logarithms in the protocol layer. -/
namespace E84

def bits (m : ℕ) : ℕ := Nat.clog 2 m

lemma fits {m b : ℕ} : bits m ≤ b ↔ m ≤ 2^b :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).symm

lemma bits_mono {m n : ℕ} (h : m ≤ n) : bits m ≤ bits n :=
  Nat.clog_mono_right 2 h

@[simp] lemma bits_one : bits 1 = 0 := Nat.clog_one_right _

@[simp] lemma bits_pow (a : ℕ) : bits (2^a) = a :=
  Nat.clog_pow 2 a (by decide)

lemma bits_le (m : ℕ) : m ≤ 2^bits m := fits.mp le_rfl

lemma bits_lt_twice {m : ℕ} (hm : 0 < m) : 2 ^ bits m < 2 * m := by
  by_cases h : 1 < m
  · have hp : 0 < bits m := Nat.clog_pos (by decide) h
    have hh : 2 ^ (bits m).pred < m := Nat.pow_pred_clog_lt_self (by decide) h
    rw [← Nat.succ_pred_eq_of_pos hp, pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_left hh (by decide)
  · have : m = 1 := by omega
    simp [this]

lemma rounding_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    bits a + bits b ≤ bits (a * b) + 1 := by
  have hp : 2^(bits a + bits b) < 2^(bits (a*b) + 1 + 1) := by
    rw [pow_add, pow_succ, pow_succ]
    calc
      _ < (2*a)*(2*b) := Nat.mul_lt_mul_of_lt_of_lt (bits_lt_twice ha) (bits_lt_twice hb)
      _ = (a*b)*2*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bits_le _))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp)

lemma rounding_sum (L : List ℕ) (h : ∀ i ∈ L, 0 < i) :
    bits L.prod ≤ (L.map bits).sum ∧ (L.map bits).sum ≤ bits L.prod + (L.length - 1) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ i ∈ l, 0 < i := fun i hi => h i (by simp [hi])
    obtain ⟨h1,h2⟩ := ih hl
    have hp : 0 < l.prod := by
      clear h1 h2 ih h
      induction l with
      | nil => simp
      | cons x l hle =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hl x (by simp)) (hle (fun i hi => hl i (by simp [hi])))
    simp only [List.prod_cons, List.map_cons, List.sum_cons, List.length_cons]
    constructor
    · rw [fits, pow_add]
      exact Nat.mul_le_mul (bits_le a) (fits.mp h1)
    · have h3 := rounding_pair ha hp
      cases l with
      | nil => simp
      | cons b t => simp only [List.length_cons] at *; omega

end E84
