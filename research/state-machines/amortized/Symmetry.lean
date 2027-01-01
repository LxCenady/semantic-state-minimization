import Fibre

/-! Two local inequalities. The two public projections separate points within
each stored code, not necessarily within the full space. -/
noncomputable section
open Finset Real
namespace FDBlock
variable {U S J V I : Type} [Fintype U] [Fintype S] [Fintype J]

def ambiguity (z : U → S) (j : U → J) := mult (fun x => (z x,j x))

lemma swap_count (z : U → S) (j : U → J) (σ : U ≃ U)
    (hz : ∀ x, z (σ x) = z x)
    (hedge : ∀ x y, z x = z y → j x = j y → j (σ x) = j (σ y) → x = y) :
    ∑ x, ambiguity z j x * ambiguity z j (σ x) / mult z x ≤ Fintype.card U * (1 : ℝ) := by
  classical
  apply by_cells z
  intro s
  let B := cell z s
  let n (b : J) : ℝ := (B.filter (fun x => j x = b)).card
  have hn : ∑ b, n b = (B.card : ℝ) := by
    have h := sum_fiberwise B j (fun _ => (1 : ℝ))
    simpa [n] using h
  have hc (x) (hx : z x = s) : ambiguity z j x = n (j x) := by
    unfold ambiguity mult n
    congr 2
    ext y
    simp [B,hx]
  let g (x) := (j x,j (σ x))
  have hi : Set.InjOn g ↑B := by
    intro x hx y hy e
    exact hedge x y ((mem_cell.mp hx).trans (mem_cell.mp hy).symm)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
  let a (v : J × J) := n v.1 * n v.2
  calc
    _ = ∑ x ∈ B, a (g x) / B.card := by
      apply sum_congr rfl
      intro x hx
      have h := mem_cell.mp hx
      rw [hc x h,hc (σ x) ((hz x).trans h)]
      unfold mult
      rw [h]
    _ ≤ (∑ v, a v) / B.card := by
      rw [← sum_div,← sum_image hi]
      exact div_le_div_of_nonneg_right (sum_le_univ_sum_of_nonneg fun v => by
        unfold a n; positivity) (by positivity)
    _ ≤ _ := by
      unfold a
      rw [Fintype.sum_prod_type,← sum_mul_sum,hn,mul_one]
      rcases eq_or_ne B.card 0 with h|h
      · simp [B] at h
        simp [B,h]
      · rw [mul_div_cancel_right₀ _ (by exact_mod_cast h : (B.card : ℝ) ≠ 0)]

omit [Fintype J] in
lemma reveal_count [Fintype I] (z : U → S) (v : U → V) (e : U → I)
    (h : ∀ x y, z x = z y → e x = e y → v x = v y) :
    ∑ x, mult z x / mult v x ≤ (Fintype.card U : ℝ) * Fintype.card I := by
  apply by_cells z
  intro s
  have hh := menu (f := v) (cell z s) e (fun x hx y hy =>
    h x y ((mem_cell.mp hx).trans (mem_cell.mp hy).symm))
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((cell z s).card : ℝ)))
  rw [mul_sum]
  exact sum_le_sum fun x hx => by unfold mult; rw [mem_cell.mp hx, div_eq_mul_inv]

theorem local_bound [Nonempty U] [Fintype I] [Nonempty I]
    (z : U → S) (j : U → J) (σ : U ≃ U) (v : U → V) (e : U → I)
    (hz : ∀ x, z (σ x) = z x)
    (hedge : ∀ x y, z x = z y → j x = j y → j (σ x) = j (σ y) → x = y)
    (h : ∀ x y, z x = z y → e x = e y → v x = v y) :
    2 * mean (fun x => log (ambiguity z j x)) ≤
      log (Fintype.card I) + mean (fun x => log (mult v x)) := by
  have hp (x) : 0 < ambiguity z j x := mult_pos _ x
  have ha := log_bound _ (fun x => div_pos (mul_pos (hp x) (hp (σ x))) (mult_pos z x))
    zero_lt_one (swap_count z j σ hz hedge)
  have hb := log_bound _ (fun x => div_pos (mult_pos z x) (mult_pos v x))
    (by positivity) (reveal_count z v e h)
  simp only [log_div (mul_pos (hp _) (hp _)).ne' (mult_pos z _).ne',
    log_mul (hp _).ne' (hp _).ne',log_one] at ha
  simp only [log_div (mult_pos z _).ne' (mult_pos v _).ne'] at hb
  rw [mean_sub,mean_add,mean_equiv σ (fun x => log (ambiguity z j x))] at ha
  rw [mean_sub] at hb
  linarith

#print axioms local_bound
end FDBlock
