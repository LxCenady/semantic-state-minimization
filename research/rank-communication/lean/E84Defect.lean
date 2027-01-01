import E84Mode
import E84Communication
open Real Finset
noncomputable section
namespace E84

variable {n K S B : ℕ}

def freq (f : Fin n → Fin K) (i : ℕ) : ℝ :=
  if h : i<K then mult f ⟨i,h⟩/ (n:ℝ) else 0

lemma profile {f : Fin n → Fin K} (hn : 0<n) (hf : ∀ j,0<mult f j) :
    TypeClass (atLetter n K) (orbit f) n K (freq f) := by
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  have hk := (f ⟨0,hn⟩).isLt
  refine ⟨hn,by omega,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [freq,dif_pos hi]
    exact div_pos (by exact_mod_cast hf _) hr
  · have he : (∑ i,(mult f i:ℝ)/n)=1 := by
      rw [← Finset.sum_div,← Nat.cast_sum,mult_sum,div_self hr.ne']
    rw [sum_fin_eq_sum_range] at he
    exact he
  · intro x _ i hi
    simp only [atLetter,dif_pos hi]
    exact Fin.isLt _
  · intro x hx i hi
    rw [count_letter x ⟨i,hi⟩,mult_orbit hx,freq,dif_pos hi,mul_div_cancel₀ _ hr.ne']
  · intro x _ y _ h
    funext i
    have e := congrFun h i
    simpa only [pre,atLetter,dif_pos i.isLt,Fin.val_inj] using e

lemma wt_log {f : Fin n → Fin K} (hn : 0<n) (hf : ∀ j,0<mult f j) :
    (n:ℝ)*(∑ j ∈ range K,freq f j * log (freq f j)) =
      log (wt f f) - n*log n := by
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  have ht (j : Fin K) : (0:ℝ)<mult f j := by exact_mod_cast hf j
  have h1 : ∑ j ∈ range K, freq f j * log (freq f j) =
      ∑ j, (mult f j:ℝ)/n * log ((mult f j:ℝ)/n) := by
    rw [sum_fin_eq_sum_range]
    refine sum_congr rfl fun i hi => ?_
    simp only [freq,dif_pos (mem_range.mp hi)]
  have hw : ∀ j ∈ (univ:Finset (Fin K)), (↑(mult f j^mult f j):ℝ)≠0 :=
    fun j _ => by exact_mod_cast (Nat.pow_pos (hf j)).ne'
  rw [h1,wt,Nat.cast_prod,log_prod _ _ hw,mul_sum]
  simp only [Nat.cast_pow,log_pow]
  have he : (n:ℝ)*log n=∑ j,(mult f j:ℝ)*log n := by
    rw [← sum_mul,← Nat.cast_sum,mult_sum]
  rw [he,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [log_div (ht i).ne' hr.ne',← mul_assoc,mul_div_cancel₀ _ hr.ne']
  ring

/-- The integer mode proof gives the finite program's count-of-types penalty. -/
theorem defect_le {f : Fin n → Fin K} (hn : 0<n) (hf : ∀ j,0<mult f j) :
    defect (orbit f).card n K (freq f) ≤ log ((K+n-1).choose n) / log 2 := by
  have hr : (0:ℝ)<n := by exact_mod_cast hn
  have hk : 0<K := (Nat.zero_le _).trans_lt (f ⟨0,hn⟩).isLt
  have hp : (0:ℝ)<(K+n-1).choose n := by exact_mod_cast Nat.choose_pos (by omega : n≤K+n-1)
  have hc := rpos (orbit_ne f)
  have hw : (0:ℝ)<wt f f := by
    exact_mod_cast (show 0<wt f f from prod_pos fun i _ => Nat.pow_pos (hf i))
  have he := log_le_log (show (0:ℝ)<↑(n^n:ℕ) by positivity) (Nat.cast_le.mpr (type_mode f))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,log_pow,log_mul (mul_pos hp hc).ne' hw.ne',
    log_mul hp.ne' hc.ne'] at he
  rw [defect,neg_mul,wt_log hn hf]
  exact div_le_div_of_nonneg_right (by linarith only [he]) ltwo.le
end E84
