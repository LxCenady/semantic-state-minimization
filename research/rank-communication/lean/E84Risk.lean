import E84Kappa
/-! Counting form of the finite log-loss (Gibbs) inequality. -/
open Finset Real
noncomputable section
namespace E84

variable {α β : Type*} [DecidableEq β] {s t : Finset α} {f : α → β} {A : Finset β}

def prob (s : Finset α) (f : α → β) (b : β) : ℝ :=
  ((s.filter (fun x => f x = b)).card : ℝ) / s.card

def loss (s : Finset α) (f : α → β) (x : α) := -log (prob s f (f x))

lemma rpos (hs : s.Nonempty) : (0:ℝ)<s.card := by exact_mod_cast hs.card_pos

lemma prob_nn (s : Finset α) (f : α → β) (b : β) : 0 ≤ prob s f b := by
  unfold prob
  positivity

lemma prob_pos {b : β} (hb : b ∈ s.image f) : 0 < prob s f b := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact div_pos (rpos ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩) (rpos ⟨x,hx⟩)

lemma scale_prob (hs : s.Nonempty) (f : α → β) (b : β) :
    (s.card:ℝ) * prob s f b = (s.filter fun x => f x=b).card :=
  mul_div_cancel₀ _ (rpos hs).ne'

lemma prob_sum (hs : s.Nonempty) (ha : ∀ x ∈ s, f x ∈ A) :
    ∑ b ∈ A, prob s f b = 1 := by
  simp only [prob,← sum_div,← Nat.cast_sum]
  rw [← card_eq_sum_card_fiberwise (f:=f) (s:=s) (t:=A) (fun x hx => ha x hx)]
  exact div_self (rpos hs).ne'

lemma weighted (hs : s.Nonempty) (ha : ∀ x ∈ s, f x ∈ A) (u : β → ℝ) :
    (s.card:ℝ) * ∑ b ∈ A, prob s f b * u b = ∑ x ∈ s, u (f x) := by
  rw [← sum_fiberwise_of_maps_to' ha u,mul_sum]
  exact sum_congr rfl fun b _ => by rw [← mul_assoc,scale_prob hs,sum_const,nsmul_eq_mul]

lemma mean_loss (hs : s.Nonempty) (ha : ∀ x ∈ s, f x ∈ A) :
    (s.card:ℝ) * ∑ b ∈ A, negMulLog (prob s f b) = ∑ x ∈ s, loss s f x := by
  simp only [negMulLog_def, neg_mul, ← mul_neg]
  exact weighted hs ha (fun b => -log (prob s f b))

lemma penny {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    negMulLog p ≤ p*(-log q) + (q-p) := by
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  have e := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at e
  simp only [negMulLog_def]
  linarith

theorem gibbs (hs : s.Nonempty) (f : α → β) (q : β → ℝ)
    (hq : ∀ b ∈ s.image f, 0 < q b) (ht : ∑ b ∈ s.image f, q b ≤ 1) :
    ∑ x ∈ s, loss s f x ≤ ∑ x ∈ s, -log (q (f x)) := by
  have ha : ∀ x ∈ s, f x ∈ s.image f := fun x hx => mem_image_of_mem f hx
  rw [← mean_loss hs ha,← weighted hs ha (fun b => -log (q b))]
  have h := sum_le_sum (s:=s.image f) (fun b hb => penny (prob_pos hb) (hq b hb))
  rw [sum_add_distrib,sum_sub_distrib,prob_sum hs ha] at h
  apply mul_le_mul_of_nonneg_left _ (rpos hs).le
  linarith

lemma loss_refine (hs : s.Nonempty) (h : s ⊆ t) (f : α → β) :
    ∑ x ∈ s, loss s f x ≤ ∑ x ∈ s, loss t f x := by
  have ht := hs.mono h
  refine gibbs hs f (prob t f) (fun b hb => prob_pos (image_subset_image h hb)) ?_
  apply le_trans (sum_le_sum_of_subset_of_nonneg (image_subset_image (f:=f) h)
    (fun b _ _ => prob_nn t f b))
  exact (prob_sum ht (fun x hx => mem_image_of_mem f hx)).le

lemma loss_cap (hs : s.Nonempty) (f : α → β) :
    ∑ x ∈ s, loss s f x ≤ (s.card:ℝ)*log (s.image f).card := by
  have hi := rpos (hs.image f)
  have h := gibbs hs f (fun _ => ((s.image f).card:ℝ)⁻¹) (fun _ _ => inv_pos.mpr hi)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hi.ne'])
  simpa [log_inv] using h

lemma loss_binary (hs : s.Nonempty) (b : α → Bool) :
    (s.card:ℝ)*H (prob s b true) = ∑ x ∈ s, (loss s b x/log 2) := by
  have ha : ∀ x ∈ s, b x ∈ univ := fun _ _ => mem_univ _
  have h := prob_sum hs ha
  rw [Fintype.sum_bool] at h
  rw [← sum_div,← mean_loss hs ha,Fintype.sum_bool,H,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1 - prob s b true = prob s b false by linarith,
    mul_div_assoc]

end E84
