import E84Window
import E84Achieve

open Finset Real
noncomputable section
namespace E84.Shape
variable {k d w : ℕ} (r : Shape d) {f : Fin w → Fin d}

lemma band_formula (k v : ℕ) :
    r.band k v = ∑ l : Fin d, if l.val≤v ∧ v<k+l.val then r.p l else 0 := by
  rw [band,cdf,cdf,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp <;> omega

lemma label_freq (σ : Ranking (k*w)) (a : Arrangement k f)
    (hf : ∀ j, (mult f j:ℝ)=w*r.p j) (v : Fin (k+d)) :
    (mult (label σ a) v:ℝ) ≤ w*r.band k v.val := by
  have he : (mult (label σ a) v : ℝ) = ∑ i, if label σ a i=v then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mult]
  rw [he,← sum_fiberwise univ (off σ a),band_formula,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases h : l.val≤v.val ∧ v.val<k+l.val
  · rw [if_pos h,← hf]
    exact_mod_cast (show ((univ.filter fun i => off σ a i=l).filter
      (fun i => label σ a i=v)).card ≤ mult f l by
        simpa only [Fin.ext_iff] using limited σ a v.val l)
  rw [if_neg h,mul_zero]
  suffices he : ((univ.filter fun i => off σ a i=l).filter
      (fun i => label σ a i=v)) = ∅ by simp [he]
  ext i
  have no : ¬ i ∈ (∅ : Finset (Fin (k*w))) := by simp
  rw [iff_false_intro no,iff_false]
  intro hi
  obtain ⟨u,e⟩ := mem_filter.mp hi
  have he := congrArg Fin.val e
  change (block k w (σ i)).val+(off σ a i).val = v.val at he
  rw [(mem_filter.mp u).2] at he
  have hh := (block k w (σ i)).isLt
  omega

def law (k : ℕ) (v : Fin (k+d)) : ℝ := r.band k v.val / k

lemma normalized_law (hk : 0<k) : ∑ v, r.law k v = 1 := by
  simp only [law,← sum_div,band_sum,div_self (show (k:ℝ)≠0 by positivity)]

lemma label_cost (σ : Ranking (k*w)) (a : Arrangement k f)
    (hf : ∀ j, (mult f j:ℝ)=w*r.p j) (hk : 0<k) :
    (∀ i, 0 < r.law k (label σ a i)) ∧
    (∑ i,-log (r.law k (label σ a i))) ≤ (k:ℝ)*w*log k+w*r.C*log 2 := by
  have hm (v : Fin (k+d)) := r.label_freq σ a hf v
  have hp (v : Fin (k+d)) (h : 0<mult (label σ a) v) :
      0<r.band k v.val := by
    have h' : (0:ℝ)<mult (label σ a) v := by exact_mod_cast h
    exact pos_of_mul_pos_right (h'.trans_le (hm v)) (Nat.cast_nonneg w)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  constructor
  · intro i
    exact div_pos (hp _ (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)) (by positivity)
  rw [← sum_fiberwise univ (label σ a)]
  refine le_trans (b:=∑ v : Fin (k+d),(w:ℝ)*(negMulLog (r.band k v.val)+
    r.band k v.val * log k)) (sum_le_sum (fun v _ => ?_)) ?_
  · have hs : (∑ i ∈ univ.filter (fun i => label σ a i=v),
        -log (r.law k (label σ a i))) = (mult (label σ a) v:ℝ) * -log (r.law k v) := by
      rw [mult,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
    rw [hs]
    rcases eq_or_ne (r.band k v.val) 0 with h|h
    · simp [law,h]
    have hv := (r.band_unit k v.val).1.lt_of_ne (Ne.symm h)
    rw [law,log_div h (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hm v) (by
      linarith only [log_nonpos hv.le (r.band_unit k v.val).2,log_nonneg hk'] :
      0≤-(log (r.band k v.val)-log k))).trans_eq ?_
    rw [negMulLog_def]
    ring
  · rw [← mul_sum,sum_add_distrib,← sum_mul,band_sum]
    linarith only [mul_le_mul_of_nonneg_left (r.band_price k) (Nat.cast_nonneg w)]

end E84.Shape
