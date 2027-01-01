import Count
noncomputable section
open Finset Real
namespace FDStar

lemma factorial_log (t N : ℕ) :
    t * log ((N : ℝ)+1) - (N+1) ≤ log t.factorial := by
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have ht : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos _
  have h := log_le_log (div_pos (pow_pos hn t) ht) (pow_div_factorial_le_exp _ hn.le t)
  rw [log_div (by positivity) ht.ne',log_pow,log_exp] at h
  linarith

def affordable (N t L A M : ℕ) :=
  (3*(t : ℝ) + L) * log ((N:ℝ)+1) + A * log M + 21 * N ≤ A * log ((N:ℝ)+1)

lemma shrink {p N t L A M : ℕ} (hn : 0 < N) (hm : 0 < M) (ht : t ≤ N) (ha : A ≤ N)
    (hc : p * t.factorial ≤ (t+1)^(4*t+L) * 16^N * M^A * N^(N-A))
    (hb : affordable N t L A M) :
    (p : ℝ) ≤ N.factorial * exp (-(N : ℝ)) := by
  by_cases hp : p = 0
  · rw [hp, Nat.cast_zero]; positivity
  have hF : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos _
  have hF' : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos _
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hP : 0 < (p : ℝ) := by positivity
  have h0 : (p : ℝ) * t.factorial ≤ ((N : ℝ)+1)^(4*t+L) * 16^N * (M:ℝ)^A * (N+1:ℝ)^(N-A) := by
    have hc' : (p : ℝ) * t.factorial ≤ ((t : ℝ)+1)^(4*t+L) * 16^N * (M:ℝ)^A * (N:ℝ)^(N-A) :=
      by exact_mod_cast hc
    apply le_trans hc'
    gcongr; linarith
  have hh := log_le_log (mul_pos hP hF) h0
  rw [log_mul hP.ne' hF.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub ha] at hh
  rw [← log_le_log_iff hP (by positivity),log_mul hF'.ne' (exp_pos _).ne',log_exp]
  have h16 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)) hN.le
  unfold affordable at hb
  linarith [factorial_log t N,factorial_log N N]

lemma small_cost {N E t M : ℕ}
    (ht : 3*t + 52*E ≤ N)
    (he : 21 * (N : ℝ) ≤ E * log ((N:ℝ)+1)) (hm : 1 ≤ M)
    (hM : (N : ℝ) * log M ≤ E * log ((N:ℝ)+1)) :
    affordable N t E (N-46*E) M := by
  have hl : 0 ≤ log ((N : ℝ)+1) := log_nonneg (by simp)
  have h1 : 3*(t : ℝ)+52*E ≤ N := by exact_mod_cast ht
  have h2 := mul_le_mul_of_nonneg_right h1 hl
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) E)
    (log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ M))
  unfold affordable
  rw [Nat.cast_sub (by omega : 46*E ≤ N),Nat.cast_mul,Nat.cast_ofNat]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) E) hl]

lemma large_cost {N E t M : ℕ}
    (ht : t ≤ 2*E)
    (he : 21 * (N : ℝ) ≤ E * log ((N:ℝ)+1))
    (hM : 3 * log M ≤ 2 * log ((N:ℝ)+1)) :
    affordable N t (5*E) (42*E) M := by
  have hl : 0 ≤ log ((N : ℝ)+1) := log_nonneg (by simp)
  have h1 : (t : ℝ) ≤ 2*E := by exact_mod_cast ht
  have h2 := mul_le_mul_of_nonneg_right h1 hl
  have h3 := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) E)
  unfold affordable
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) E) hl]

variable {V : Type} [Fintype V] [DecidableEq V]
def many (s : Equiv.Perm V) (T L A M : ℕ) :=
  (range (T+1)).biUnion fun t => event s t L A M

lemma rare (s : Equiv.Perm V) {N T L A M : ℕ} (hN : Fintype.card V = N) (hn : 0 < N)
    (hm : 0 < M) (ht : T ≤ N) (ha : A ≤ N) (hc : ∀ t ≤ T, affordable N t L A M) :
    ((many s T L A M).card : ℝ) ≤ ((N : ℝ)+1) * (N.factorial * exp (-(N : ℝ))) := by
  have he (t) (h : t ∈ range (T+1)) :
      ((event s t L A M).card : ℝ) ≤ N.factorial * exp (-(N : ℝ)) := by
    have h1 := Nat.le_of_lt_succ (mem_range.mp h)
    have h2 := count_tickets s t L A hm
    rw [hN] at h2
    exact shrink hn hm (h1.trans ht) ha h2 (hc t h1)
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    (card_biUnion_le (s := range (T+1)) (t := fun t => event s t L A M))
  rw [Nat.cast_sum] at hh
  exact hh.trans ((sum_le_sum he).trans (by
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    gcongr))

#print axioms rare
end FDStar
