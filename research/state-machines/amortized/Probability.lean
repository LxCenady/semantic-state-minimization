import Sieve

/-! Theorem C. Probability is the uniform counting measure on the entire
permutation group of the roots. The first permutation is always fixed. -/
noncomputable section
open Finset Split FDBlock Real Filter Topology
namespace FDStar

lemma Ngrow : Tendsto N atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro n
  have ht : n < 2^n := Nat.lt_two_pow_self
  exact ht.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 8) n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))

lemma eventual_bad (d : ℕ) (hd : 300 ≤ d) :
    ∀ᶠ n in atTop, ((bad n (N n/d)).card : ℝ) ≤
      2 * ((N n:ℝ)+1) * ((N n).factorial * exp (-(N n : ℝ))) := by
  let k := 2*d
  have hl : Tendsto (fun n => log ((N n : ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (show (fun n => (N n:ℝ)) ≤ fun n => (N n:ℝ)+1 from fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp Ngrow))
  filter_upwards [Ngrow.eventually (eventually_ge_atTop (k*8^k*k)),
    Ngrow.eventually (eventually_ge_atTop d),
    hl.eventually (eventually_ge_atTop (((k+1:ℕ):ℝ) * (21 + log ((2:ℝ)^(k+1)))))] with n hn hN hlog
  obtain ⟨D,hD,hc⟩ := few_seeds n k
  have hd' : 0 < d := by omega
  have h1 : D.card ≤ N n/d := by
    apply (Nat.le_div_iff_mul_le hd').mpr
    change D.card * k ≤ N n + k * 8 ^ k * k at hc
    rw [show D.card*k = 2*(D.card*d) by unfold k; ring] at hc
    omega
  have h2 : 52*(N n / d) ≤ N n :=
    (Nat.mul_le_mul_right _ (show 52 ≤ d by omega)).trans (Nat.mul_div_le _ _)
  have h3 : N n < (k+1)*(N n/d) := by
    have h4 : 1 ≤ N n/d := (Nat.le_div_iff_mul_le hd').mpr (by simpa)
    have h5 := Nat.mul_le_mul_left d h4
    have h6 := Nat.mod_lt (N n) hd'
    have h7 := Nat.mod_add_div (N n) d
    rw [show (k+1)*(N n/d) = 2*(d*(N n/d)) + N n/d by unfold k;ring]
    omega
  exact finite_bad D hD h1 h3 h2 hlog

def countOK (ε : ℝ) (n : ℕ) : Finset (Equiv.Perm (W n)) := by
  classical
  exact univ.filter fun p =>
    (1/3-ε) * (N n:ℝ) ≤ need p ∧ 42*need p ≤ 20*N n + 1341 ∧
    E84.bits (need p) = 3*(n+1)-1

lemma good_outside {ε : ℝ} {d n : ℕ} (hd : 300 ≤ d) (he : 52 ≤ 3*ε*d)
    (hn : 3 ≤ n) : univ \ bad n (N n/d) ⊆ countOK ε n := by
  classical
  intro p hp
  have h := (mem_sdiff.mp hp).2
  simp only [bad,mem_filter,mem_univ,true_and,not_le] at h
  have h1 := Nat.mul_div_le (N n) d
  have h2 := (Nat.mul_le_mul_right (N n/d) hd).trans h1
  have hw : 8^(n+1) < 4 * need p := by change N n < _;omega
  unfold countOK
  refine mem_filter.mpr ⟨mem_univ _,?_,upper p,width p hn hw⟩
  have h3 : (N n : ℝ) < 3*need p + 52*↑(N n/d) := by exact_mod_cast h
  have h4 : (d : ℝ) * ↑(N n/d) ≤ N n := by exact_mod_cast h1
  have he' : 0 ≤ ε := by
    apply le_of_not_gt
    intro h'
    linarith [mul_nonpos_of_nonpos_of_nonneg h'.le (Nat.cast_nonneg (α := ℝ) d)]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (N n/d)),
    mul_le_mul_of_nonneg_left h4 he']

lemma error_zero :
    Tendsto (fun n => 4 * ((N n : ℝ) * exp (-(N n:ℝ)))) atTop (𝓝 0) := by
  have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp Ngrow)
  simpa [Function.comp_def] using hx.const_mul 4

theorem theorem_C {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((countOK ε n).card : ℝ) / Fintype.card (Equiv.Perm (W n))) atTop (𝓝 1) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max 300 (52 / (3*ε)))
  have hd1 : 300 ≤ d := by exact_mod_cast (le_max_left _ _).trans hd.le
  have hd2 : 52 ≤ 3*ε*d := (div_le_iff₀ (by positivity : 0 < 3*ε)).mp
    ((le_max_right _ _).trans hd.le) |>.trans_eq (mul_comm _ _)
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.sub error_zero
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventual_bad d hd1,eventually_ge_atTop 3] with n hb hn
    have hc := card_sdiff_add_card_eq_card (subset_univ (bad n (N n/d)))
    have hi := card_le_card (good_outside hd1 hd2 hn)
    rw [card_univ,Fintype.card_perm,size] at hc
    have hh : ((N n).factorial : ℝ) ≤ (countOK ε n).card + ((bad n (N n/d)).card : ℝ) :=
      by exact_mod_cast (show (N n).factorial ≤ (countOK ε n).card + (bad n (N n/d)).card by omega)
    have hN : (1 : ℝ) ≤ N n := by exact_mod_cast Nat.one_le_pow (n+1) 8 (by decide)
    have hF : (0:ℝ) < (N n).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [Fintype.card_perm,size,le_div_iff₀ hF]
    linarith [mul_le_mul_of_nonneg_right hN (mul_nonneg hF.le (exp_pos (-(N n:ℝ))).le)]
  · filter_upwards with n
    have h : (0 : ℝ) < Fintype.card (Equiv.Perm (W n)) := by exact_mod_cast Fintype.card_pos
    exact (div_le_one h).mpr (Nat.cast_le.mpr (card_le_univ _))

#print axioms theorem_C
end FDStar
