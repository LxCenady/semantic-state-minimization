import E84Tangent
import E84Risk
open Real Finset
noncomputable section
namespace E84

variable {α : Type*} {s : Finset α} {K : ℕ} {f : α → ℕ}

def cut (f : α → ℕ) (j : ℕ) (x : α) : Bool := decide (f x < j)
def cdf (s : Finset α) (f : α → ℕ) (j : ℕ) := prob s (cut f j) true

lemma cdf_eq (s : Finset α) (f : α → ℕ) (j : ℕ) :
    cdf s f j = (∑ x ∈ s, if f x < j then (1:ℝ) else 0) / s.card := by
  simp [cdf,prob,cut,sum_boole]

lemma cdf_change (s : Finset α) (f : α → ℕ) (j : ℕ) :
    change (cdf s f) j = prob s f j := by
  rw [change,cdf_eq,cdf_eq,← sub_div,← sum_sub_distrib,prob,← sum_boole]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  split_ifs <;> first | omega | norm_num

lemma cdf_incr (s : Finset α) (f : α → ℕ) (j : ℕ) :
    0 ≤ cdf s f j ∧ cdf s f j ≤ cdf s f (j+1) ∧ cdf s f (j+1) ≤ 1 := by
  have h := prob_nn s f j
  rw [← cdf_change,change] at h
  refine ⟨prob_nn s (cut f j) true, sub_nonneg.mp h, ?_⟩
  by_cases hs : s.Nonempty
  · apply (div_le_one (rpos hs)).mpr
    exact_mod_cast card_filter_le _ _
  · simp [not_nonempty_iff_eq_empty.mp hs,cdf,prob]

theorem letter (hs : s.Nonempty) (hf : ∀ x ∈ s, f x < K)
    {p : ℕ → ℝ} (hp : ∀ j < K, 0 < p j) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ s, (log κ + log t + 1 + loss s f x + log (p (f x))) ≤
      t * (grid K p (fun j => ∑ x ∈ s, loss s (cut f j) x / log 2) +
        (∑ x ∈ s, p (f x))/(2*log 2)) := by
  have ha : ∀ x ∈ s, f x ∈ range K := fun x hx => mem_range.mpr (hf x hx)
  have h0 : cdf s f 0 = 0 := by simp [cdf_eq]
  have h1 : cdf s f K = 1 := by
    rw [cdf_eq,sum_congr rfl (g:=fun _ => (1:ℝ)) (fun x hx => if_pos (hf x hx)),
       sum_const,nsmul_eq_mul,mul_one,div_self (rpos hs).ne']
  have h := tangent hp h0 h1 (fun j _ => cdf_incr s f j) ht
  simp only [cdf_change] at h
  have e := mul_le_mul_of_nonneg_left h (rpos hs).le
  rw [mul_add,mul_add,mean_loss hs ha,weighted hs ha (fun j => log (p j)),
    mul_left_comm _ t,mul_add _ (grid _ _ _) _,← grid_scale,← mul_div_assoc,weighted hs ha p] at e
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  simp only [cdf,loss_binary hs] at e
  linarith only [e]
end E84
