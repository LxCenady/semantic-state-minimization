import RowsOutputGrid

/-! Uniform lower bounds including the empty index, zero rank and
budgets too small to pay for a distinguishing suffix. -/
namespace SSM.Rows.Menu
noncomputable section
open scoped Classical
open SSM.Window SSM.Exposed
variable {I A Y S : Type} {L : ℕ} [Fintype I] [Fintype A]
    (d : I → Dictionary A L) {r : Reference d} {legal : (I → ℤ) → Y → Prop}
    {K N C : ℕ} [Fintype S] {encode : Stream A → S}

def charge (C : ℕ) := 3*C + 2

theorem charge_pos (C : ℕ) : 0 < charge C := by unfold charge; omega

theorem charge_fit {n : ℕ} (pos : 0 < n) (fit : n * charge C ≤ N) :
    2*n + (1+n+n)*C ≤ N := by
  unfold charge at fit
  nlinarith [Nat.mul_le_mul_right C pos]

theorem charge_scale (N K C : ℕ) : scale N K ≤ charge C * scale (N/charge C) K := by
  have h := (Nat.div_lt_iff_lt_mul (charge_pos C)).mp (scale_gt (N/charge C) K)
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mpr
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

def lowerFactor (C : ℕ) := charge C * factor (Fintype.card (maxima d)) (Fintype.card (State d))

theorem lower_pos (C : ℕ) : 0 < lowerFactor d C := by
  unfold lowerFactor factor
  have := charge_pos C
  positivity

theorem output_lower (tests : Witnesses d r legal C)
    (online : Online K encode) (read : S → ℕ → Table A → Y)
    (ok : Correct d legal N K encode read) :
    scale N K ^ rho (selected d r) K ≤
      lowerFactor d C ^ Fintype.card (maxima d) * Fintype.card S := by
  let q := Fintype.card (State d)
  let b := Fintype.card (maxima d)
  let rank := rho (selected d r) K
  let n := N / charge C
  let m := n/(K+1)/factor b q
  have le : rank ≤ b := selected_rank d r K
  have h : (m+1)^rank ≤ Fintype.card S := by
    by_cases pos : 0 < n
    · obtain ⟨pairs⟩ : Nonempty (Pairs (selected d r) K (2*(K+1+q)) rank) :=
        projected_pairs d (projection d r) K
      exact output_grid d tests online read ok (charge_fit pos (Nat.div_mul_le_self _ _))
        pairs (grid_fit n K rank q b le)
    · have : Nonempty S := ⟨encode []⟩
      have zero : n = 0 := Nat.eq_zero_of_not_pos pos
      simpa [m,zero] using (show 1 ≤ Fintype.card S from Fintype.card_pos (α:=S))
  have scale_le : scale N K ≤ lowerFactor d C * (m+1) := by
    refine (charge_scale N K C).trans ?_
    unfold lowerFactor
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (grid_scale n K b q)
  refine (Nat.pow_le_pow_left scale_le rank).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (lower_pos d C) le) h

theorem scaled_lower (tests : Witnesses d r legal C)
    (online : Online K encode) (read : S → ℕ → Table A → Y)
    (ok : Correct d legal N K encode read) :
    realScale N K ^ rho (selected d r) K ≤
      ((2:ℝ) * lowerFactor d C) ^ Fintype.card (maxima d) * Fintype.card S := by
  have nonneg : 0 ≤ realScale N K := by unfold realScale; positivity
  refine (pow_le_pow_left₀ nonneg (scale_bounds N K).2 _).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (selected_rank d r K))
  · exact_mod_cast output_lower d tests online read ok
  · positivity
  · positivity

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.scaled_lower
