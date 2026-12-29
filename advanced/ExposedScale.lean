import ExposedProject
import TwoScaleReal

/-! Cost of reserving room for the two copies and a test suffix.
All factors are uniform in both the horizon and the window. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.TwoScale
variable {Q A : Type} {D N K C : ℕ}

def overhead (C : ℕ) := 3*C+2

theorem overhead_pos (C : ℕ) : 0 < overhead C := by unfold overhead; omega

theorem reserve {n : ℕ} (pos : 0 < n) (le : n * overhead C ≤ N) :
    2*n+(1+n+n)*C ≤ N := by
  unfold overhead at le
  nlinarith [Nat.mul_le_mul_right C pos]

theorem shrink (N D : ℕ) (p : 0 < D) :
    1 + N ≤ D * (1 + N/D) := by
  rw [mul_comm,add_comm 1 N]
  exact (Nat.div_lt_iff_lt_mul p).mp (show N/D < 1+N/D by omega)

theorem shrink_scale (a b t N K D : ℕ) (p : 0 < D) (dim : a+b ≤ t) :
    scale a b N K ≤ D^t * scale a b (N/D) K := by
  have h := shrink (N/K) D p
  rw [Nat.div_div_eq_div_mul,mul_comm K,← Nat.div_div_eq_div_mul] at h
  have g := Nat.mul_le_mul (Nat.pow_le_pow_left (shrink N D p) a)
    (Nat.pow_le_pow_left h b)
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add] at g
  exact g.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p dim))

theorem ranks_le (M : System Q A (Fin D)) (z : Q → Vec D) (K : ℕ) :
    h M + (r M z K - h M) ≤ D := by
  rw [Nat.add_sub_of_le (ranks M z K)]
  simpa [r,Vec] using (V M z (K-1)).finrank_le

theorem real_shrink (M : System Q A (Fin D)) (z : Q → Vec D) (N : ℕ)
    (hk : 0 < K) (C : ℕ) :
    realScale (h M) (r M z K - h M) N K ≤
      ((2:ℝ)*overhead C)^D * scale (h M) (r M z K - h M) (N/overhead C) K := by
  have dim := ranks_le M z K
  refine (real_le_scale _ _ _ _ hk).trans ?_
  rw [mul_pow,mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show r M z K - h M ≤ D by omega)) ?_ (by positivity) (by positivity)
  exact_mod_cast shrink_scale _ _ D N K _ (overhead_pos C) dim

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.real_shrink
