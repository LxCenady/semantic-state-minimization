import E84Integral
open Finset Real intervalIntegral
noncomputable section
namespace E84

def grid (K : ℕ) (p y : ℕ → ℝ) := ∑ j ∈ range K, p j * ((y j + y (j+1))/2)

lemma grid_mono {K : ℕ} {p y z : ℕ → ℝ} (hp : ∀ j < K, 0 ≤ p j)
    (h : ∀ j ≤ K, y j ≤ z j) : grid K p y ≤ grid K p z := by
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hp j (mem_range.mp hj))
  exact div_le_div_of_nonneg_right
    (add_le_add (h j (mem_range.mp hj).le) (h _ (mem_range.mp hj))) (by norm_num)

lemma grid_scale (K : ℕ) (p y : ℕ → ℝ) (a : ℝ) :
    grid K p (fun j => a*y j) = a * grid K p y := by
  unfold grid
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma grid_sum {α : Type*} (K : ℕ) (p : ℕ → ℝ) (s : Finset α) (y : α → ℕ → ℝ) :
    grid K p (fun j => ∑ x ∈ s, y x j) = ∑ x ∈ s, grid K p (y x) := by
  unfold grid
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, sum_div, mul_sum]

def cap (K : ℕ) (j : ℕ) : ℝ := if j=0 ∨ j=K then 0 else 1

lemma grid_cap {K : ℕ} (hk : 0 < K) {p : ℕ → ℝ} (hp : ∑ j ∈ range K, p j = 1) :
    grid K p (cap K) = 1 - (p 0 + p (K-1))/2 := by
  calc
    _ = ∑ j ∈ range K, (p j - ((if j=0 then p j else 0)+(if j=K-1 then p j else 0))/2) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      simp only [cap,show j ≠ K by omega,show j+1 ≠ 0 by omega, show j+1=K ↔ j=K-1 by omega,
        or_false,false_or]
      split_ifs <;> ring
    _ = _ := by
      rw [sum_sub_distrib,hp,← sum_div,sum_add_distrib]
      simp [hk,show K-1<K by omega]

def change (F : ℕ → ℝ) (j : ℕ) := F (j+1) - F j

/-- A deterministic, finite CDF. Cells of zero conditional mass are admitted. -/
theorem tangent {K : ℕ} {p F : ℕ → ℝ} (hp : ∀ j < K, 0 < p j)
    (h0 : F 0 = 0) (h1 : F K = 1)
    (hF : ∀ j < K, 0 ≤ F j ∧ F j ≤ F (j+1) ∧ F (j+1) ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    log κ + log t + 1 + (∑ j ∈ range K, negMulLog (change F j)) +
      (∑ j ∈ range K, change F j * log (p j)) ≤
      t * (grid K p (fun j => H (F j)) +
        (∑ j ∈ range K, change F j * p j)/(2*log 2)) := by
  let G (i : ℕ) := ∫ x in (0:ℝ)..(F i), g x
  have hs : ∑ j ∈ range K, (G (j+1) - G j + negMulLog (change F j)) ≤
      ∑ j ∈ range K, (t*(p j*((H (F j)+H (F (j+1)))/2) +
      (change F j*p j)/(2*log 2)) - change F j*(log t+1) - change F j*log (p j)) := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨ha,hab,hb⟩ := hF j (mem_range.mp hj)
    have e := log_cell ha hab hb (mul_pos ht (hp j (mem_range.mp hj)))
    have eg := integral_add_adjacent_intervals (E84.int_sub le_rfl ha (hab.trans hb))
      (E84.int_sub ha hab hb)
    rw [log_mul ht.ne' (hp j (mem_range.mp hj)).ne'] at e
    dsimp only [G,change]
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e,eg]
  have hg : G K - G 0 = log κ := by simp [G,h0,h1,log_kappa]
  have hd : ∑ j ∈ range K, change F j = 1 := by simp only [change,sum_range_sub,h0,h1,sub_zero]
  rw [sum_add_distrib,sum_range_sub,hg,sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hd,
    sum_add_distrib,← sum_div] at hs
  unfold grid
  linarith

end E84
