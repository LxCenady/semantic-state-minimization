import FutureTestsLower

/-! The integer bit cost, with the three precision assertions for the same
family of experiments. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
open Real

theorem clog_bound (m : ℕ) (hm : 0 < m) :
    log m ≤ (Nat.clog 2 m : ℝ) * log 2 ∧
    (Nat.clog 2 m : ℝ) * log 2 ≤ log m + log 2 := by
  have h : 1 < (2:ℕ) := by decide
  have lo := log_le_log (by positivity : (0:ℝ) < m)
    (show (m:ℝ) ≤ 2^Nat.clog 2 m by exact_mod_cast Nat.le_pow_clog h m)
  rw [log_pow] at lo
  refine ⟨lo,?_⟩
  by_cases e : m = 1
  · subst m
    simp [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  · have ht : 1 < m := by omega
    have hi := log_le_log (by positivity : (0:ℝ) < 2^(Nat.clog 2 m).pred)
      (show (2:ℝ)^(Nat.clog 2 m).pred ≤ m by
        exact_mod_cast (Nat.pow_pred_clog_lt_self h ht).le)
    rw [log_pow] at hi
    have hp := Nat.clog_pos h ht
    have eq : ((Nat.clog 2 m).pred:ℝ) + 1 = Nat.clog 2 m := by exact_mod_cast Nat.succ_pred_eq_of_pos hp
    rw [← eq]
    linarith

namespace Model
variable {P d : ℕ} {M : Model P d}

def bits (A : M.Start) (ε : ℝ) : ℕ := Nat.clog 2 (optimum A ε)

/-- A b-bit fixed-length word allows at most 2^b private labels. -/
theorem bit_minimum (hf : M.Forgets) (A : M.Start) {ε : ℝ} (he : 0 < ε) :
    IsLeast {b : ℕ | ∃ m ≤ 2^b, feasible A ε m} (bits A ε) := by
  have h := achieved A hf he
  refine ⟨⟨_,Nat.le_pow_clog (by decide : 1 < 2) _,h.1⟩,?_⟩
  rintro b ⟨m,hb,ok⟩
  exact (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp ((h.2 ok).trans hb)

variable (T : M.Family)

theorem bit_rate [NeZero P] (hf : M.Forgets) (poly : M.Polytopes) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : M.Start, DenseStart A → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |(bits A ε : ℝ) - (maxRank T : ℝ) * (log (1/ε) / log 2)| ≤ C := by
  obtain ⟨a,b,ha,_,bounds⟩ := optimal_power T hf poly
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨(|log a| + |log b| + log 2) / log 2,by positivity,?_⟩
  intro A hd ε he h1
  obtain ⟨lo,hi⟩ := bounds A hd ε he h1
  have hp := ha.trans_le lo
  have hm : 0 < optimum A ε := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at hp
    exact lt_irrefl _ hp
  have l := log_le_log ha lo
  have u := log_le_log hp hi
  rw [log_mul (by positivity) (by positivity),log_pow] at l u
  obtain ⟨bl,bu⟩ := clog_bound _ hm
  rw [bits,one_div,log_inv,← mul_div_assoc,le_div_iff₀ two]
  rw [← abs_of_pos two,← abs_mul,abs_of_pos two,sub_mul,div_mul_cancel₀ _ two.ne',abs_le]
  constructor <;> linarith [neg_le_abs (log a),le_abs_self (log b),
    abs_nonneg (log a),abs_nonneg (log b)]

/-- A finite family of future tests, the net comparison under forgetting
and the integer-bit estimate for full-dimensional polytopes. -/
theorem theorem_eleven (M : Model P d) [NeZero P] :
    ∃ T : M.Family, (∑ p, Fintype.card (T p).I) ≤ P * (d+1).choose 2 ∧
      (∀ p (x y : M.Point p), (T p).sig x = (T p).sig y →
        ∀ t : M.Exp p, t.answer x = t.answer y) ∧
      (M.Forgets →
        (∃ L U : ℕ, 0 < L ∧ 0 < U ∧ ∀ A : M.Start, DenseStart A →
          ∀ ε : ℝ, 0 < ε → IsLeast {m | feasible A ε m} (optimum A ε) ∧
            largest T ε ≤ L * optimum A ε ∧ optimum A ε ≤ U * largest T ε) ∧
        (M.Polytopes →
          (∃ p, ∃ x ∈ M.X p, (T p).rank x = maxRank T) ∧
          (∀ p, ∀ x ∈ M.X p, (T p).rank x ≤ maxRank T) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ A : M.Start, DenseStart A → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            IsLeast {b : ℕ | ∃ m ≤ 2^b, feasible A ε m} (bits A ε) ∧
            |(bits A ε : ℝ) - (maxRank T : ℝ) * (log (1/ε) / log 2)| ≤ C)) := by
  obtain ⟨S,count,det,cover⟩ := finite_future_precision M
  refine ⟨S,count,det,fun hf => ⟨cover hf,fun poly => ?_⟩⟩
  obtain ⟨C,hc,g⟩ := bit_rate S hf poly
  exact ⟨rank_attained S,rank_le S,C,hc,fun A hd ε he he1 =>
    ⟨bit_minimum hf A he,g A hd ε he he1⟩⟩

end Model
end
end SSM.FutureTests
#print axioms SSM.FutureTests.Model.bit_minimum
#print axioms SSM.FutureTests.Model.bit_rate
#print axioms SSM.FutureTests.Model.theorem_eleven