import E84TimeGrid
import E84LowerLimit

/-! A finite-family inequality. Size is measured in bits per ground element.
density F = (#supported permutations / n!)^(1/n), including the zero case. -/
open Finset Filter Topology Real
noncomputable section
namespace E84.Sparse
variable {n K : ℕ}

def size (F : Family n) := log F.card / log 2 / n

def density (F : Family n) :=
  if (chains F).card = 0 then 0 else exp (log ((chains F).card/(n.factorial:ℝ))/n)

lemma occupy {F : Family n} (hf : (chains F).Nonempty) (h : n<K) (hn : 0<n) :
    density F * ((K:ℝ)-n) ≤ exp (log ((chains F).card*(K.choose n:ℝ)) / n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hk : (0:ℝ)<(K:ℝ)-n := by exact sub_pos.mpr (by exact_mod_cast h)
  have hf' := rpos hf
  have hd : (0:ℝ)<n.factorial := by exact_mod_cast n.factorial_pos
  have q : ((K:ℝ)-n)^n ≤ n.factorial*(K.choose n:ℝ) := by
    have hr : (K-n)^n ≤ n.factorial*K.choose n :=
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ K) n) n).trans
        ((Nat.pow_sub_le_descFactorial K n).trans_eq (Nat.descFactorial_eq_factorial_mul_choose K n))
    rw [← Nat.cast_sub h.le]
    exact_mod_cast hr
  have he : ((chains F).card/(n.factorial:ℝ))*((K:ℝ)-n)^n ≤
      (chains F).card * (K.choose n:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left q hf'.le).trans_eq (by ring)
  rw [density,if_neg hf.card_pos.ne',← exp_log hk,← exp_add,exp_le_exp]
  have hb := log_le_log (mul_pos (div_pos hf' hd) (pow_pos hk n)) he
  rw [log_mul (div_pos hf' hd).ne' (pow_pos hk n).ne',log_pow] at hb
  rw [le_div_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm (log _)]
  exact hb

theorem finite_density (F : Family n) (hn : 0<n) : κ*density F ≤ size F := by
  by_cases hf : (chains F).Nonempty
  · have ht := ((nat_inf.const_div_atTop (n:ℝ)).const_sub 1).const_mul (κ*density F)
    have hu := ((nat_inf.const_div_atTop (1:ℝ)).div_const (2*log 2)).const_add (size F)
    simp only [sub_zero,mul_one,zero_div,add_zero] at ht hu
    apply le_of_tendsto_of_tendsto ht hu
    filter_upwards [eventually_gt_atTop n] with K hk
    have a := extend_grid hf hn hk.le
    have b := occupy hf hk hn
    have hK : (0:ℝ)<K := by exact_mod_cast hn.trans hk
    apply le_trans _ a
    calc
      _ = κ * (density F * ((K:ℝ)-n))/K := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b kappa_pos.le) hK.le
  · rw [density,if_pos (by simpa [Finset.nonempty_iff_ne_empty] using hf),mul_zero]
    by_cases h : F=∅
    · simp [size,h]
    exact div_nonneg (div_nonneg
      (log_nonneg (by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))) ltwo.le)
      (Nat.cast_nonneg _)
end E84.Sparse
