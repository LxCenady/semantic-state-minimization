import E84Labels
import E84Cover
open Real Finset
noncomputable section
namespace E84
variable {d k w : ℕ}
namespace Shape

/-- For the query in rank block x, v is an installed label.
A false answer (not selected) is assigned mass q. -/
def guess (r : Shape d) (x v : ℕ) (b : Bool) : ℝ :=
  if v<x then (if b then 1 else 0)
  else if h : v-x<d then
    (if b then 1-r.q ⟨v-x,h⟩ else r.q ⟨v-x,h⟩)
  else (if b then 0 else 1)

lemma guess_norm (r : Shape d) (x v : ℕ) :
    r.guess x v true+r.guess x v false=1 := by
  simp only [guess,if_true,Bool.false_eq_true,if_false]
  split_ifs <;> ring

lemma guess_nn (r : Shape d) (x v : ℕ) (b : Bool) : 0≤r.guess x v b := by
  by_cases h : v-x<d
  · have hu := r.inside ⟨v-x,h⟩
    simp only [guess,dif_pos h]
    split_ifs <;> linarith [hu.1,hu.2]
  · simp only [guess,dif_neg h]
    split_ifs <;> norm_num

lemma guess_price (r : Shape d) (x v z : ℕ) (l : Fin d) (b : Bool)
    (hv : v=z+l.val) (ht : b=true → z≤x) (hf : b=false → x≤z) :
    0 < r.guess x v b ∧ -log (r.guess x v b) ≤
      ∑ j : Fin d, if v=x+j.val then r.charge j l else 0 := by
  have h0 (j : Fin d) (_ : j ∈ univ) :
      0 ≤ if v=x+j.val then r.charge j l else 0 := by
    split
    · exact r.price_pos j l
    exact le_rfl
  by_cases h : v<x
  · have hb : b=true := by
      cases b
      · have hu := hf rfl; omega
      · rfl
    simp only [guess,if_pos h,hb,if_true,log_one,neg_zero]
    exact ⟨zero_lt_one,sum_nonneg h0⟩
  rw [guess,if_neg h]
  by_cases h' : v-x<d
  · rw [dif_pos h']
    let j : Fin d := ⟨v-x,h'⟩
    have he : v=x+j.val := by change v=x+(v-x);omega
    have hu := r.inside j
    have hs := single_le_sum h0 (mem_univ j)
    rw [if_pos he] at hs
    refine ⟨?_,le_trans ?_ hs⟩
    · split
      · exact sub_pos.mpr hu.2
      · exact hu.1
    · change -log (if b then 1-r.q j else r.q j) ≤ r.charge j l
      cases b
      · have hx := hf rfl
        have hj : l ≤ j := by omega
        simp only [charge,Bool.false_eq_true,if_false,if_pos hj]
        split
        · exact le_rfl
        next hq =>
          split
          · exact neg_le_neg (log_le_log (sub_pos.mpr hu.2) (by linarith))
          · exact le_rfl
      · have hx := ht rfl
        have hj : j ≤ l := by omega
        simp only [charge,if_true,if_pos hj]
        split
        next hq =>
          split
          · exact neg_le_neg (log_le_log hu.1 (by linarith))
          · exact le_rfl
        exact le_rfl
  · have hb : b=false := by
      cases b
      · rfl
      · have hu := ht rfl; omega
    simp only [dif_neg h',hb,Bool.false_eq_true,if_false,log_one,neg_zero]
    exact ⟨zero_lt_one,sum_nonneg h0⟩
end Shape

lemma block_monotone (k w : ℕ) {i j : Fin (k*w)} (h : i.val ≤ j.val) :
    (block k w i).val ≤ (block k w j).val := by
  have e := (block_lt (k:=k) (w:=w) j ((block k w j).val+1)).mp (Nat.lt_succ_self _)
  exact Nat.le_of_lt_succ ((block_lt i _).mpr (h.trans_lt e))

lemma label_cost {f : Fin w → Fin d} (r : Shape d) (σ : Ranking (k*w))
    (a : Arrangement k f) (hf : ∀ j, (mult f j:ℝ)=w*r.p j) (t : Fin (k*w)) :
    let x := (block k w t).val
    let u := label σ a
    (∀ i, 0 < r.guess x (u i).val (answer t.val σ i)) ∧
    (∑ i, -log (r.guess x (u i).val (answer t.val σ i))) ≤ (w:ℝ)*r.C*log 2 := by
  let x := (block k w t).val
  let u := label σ a
  have h (i : Fin (k*w)) := r.guess_price x (u i).val (block k w (σ i)).val
    (off σ a i) (answer t.val σ i) rfl
    (fun ht => block_monotone k w (of_decide_eq_true ht).le)
    (fun hh => block_monotone k w (le_of_not_gt (of_decide_eq_false hh)))
  refine ⟨fun i => (h i).1,le_trans (sum_le_sum (fun i _ => (h i).2)) ?_⟩
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun j _ => label_price r σ a hf (x+j.val) j))
  rw [← mul_sum,Shape.C,mul_assoc, sum_mul]
  simp only [H,div_mul_cancel₀ _ ltwo.ne']
  exact le_rfl

theorem all_prefixes {f : Fin w → Fin d} (r : Shape d) (hf : ∀ j, (mult f j:ℝ)=w*r.p j)
    (s : Finset (Ranking (k*w))) (u : Labels k w d)
    (hu : ∀ σ ∈ s,u ∈ compatible σ f) (t : ℕ) :
    ((s.image (answer t)).card:ℝ) ≤ exp (w*r.C*log 2) := by
  by_cases ht : t<k*w
  · let x := (block k w ⟨t,ht⟩).val
    refine likelihood _ (fun i => r.guess x (u i).val)
      (fun i => r.guess_nn _ _) (fun i => r.guess_norm _ _) (fun y hy => ?_)
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hu σ hσ)
    exact label_cost r σ a hf ⟨t,ht⟩
  · have hc : (s.image (answer t)).card ≤ 1 := by
      refine card_le_one.mpr (fun f hf g hg => ?_)
      obtain ⟨σ,_,rfl⟩ := mem_image.mp hf
      obtain ⟨τ,_,rfl⟩ := mem_image.mp hg
      funext i
      simp [answer,(σ i).isLt.trans_le (not_lt.mp ht),(τ i).isLt.trans_le (not_lt.mp ht)]
    have hr := r.C_pos
    exact (show ((s.image (answer t)).card:ℝ) ≤ 1 by exact_mod_cast hc).trans
      (one_le_exp_iff.mpr (mul_nonneg (by positivity) ltwo.le))
end E84
