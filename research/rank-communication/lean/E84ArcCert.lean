import E84ArcBound
import E84Nodes

/-! Each tangent uses a rational Bernoulli code and each node an upper
estimate for the ordinate. Only directed integer comparisons are needed. -/
open Real Set E84.Cert
noncomputable section
namespace E84.Arc

lemma node_cap {x y m : ℕ} (hx : 0<x) (hxm : x<m) (hy : 0<y) (hym : y<m)
    (hx' : (x:ℝ)/m ∈ Tail) (hy' : (y:ℝ)/m ∈ Half)
    (e : m*up 2 1 < num down x m + num down y m) :
    branch ((x:ℝ)/m) ≤ (y:ℝ)/m := by
  obtain ⟨hu,hh⟩ := spec hx'
  have hc : (m:ℝ)*(D*log 2) < (num down x m:ℝ)+(num down y m:ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound_two.2 (Nat.cast_nonneg _))
      (by exact_mod_cast e)
  have hv := hc.trans_le (add_le_add (scaled hx hxm).1 (scaled hy hym).1)
  rw [← mul_add] at hv
  have hn : (0:ℝ) < m := by exact_mod_cast hx.trans hxm
  have hk := lt_of_mul_lt_mul_left (show
    (m:ℝ)*(D*log 2)*1 < (m:ℝ)*(D*log 2)*(H ((x:ℝ)/m)+H ((y:ℝ)/m)) by simpa using hv)
    (mul_pos hn (mul_pos D_pos ltwo)).le
  by_contra! h
  exact (lt_asymm hk) ((add_lt_add_left (strict hy' hu h) (H ((x:ℝ)/m))).trans_eq hh)

lemma bill_cap {p a : ℕ} (hp : 0<p) (h : p≤1000)
    (e : 10000*up 1000 p ≤ a*down 2 1) :
    -log ((p:ℝ)/1000)/log 2 ≤ (a:ℝ)/10000 := by
  have he : (10000:ℝ)*(up 1000 p:ℝ) ≤ (a:ℝ)*(down 2 1:ℝ) := by exact_mod_cast e
  have hc := (mul_le_mul_of_nonneg_left (bound hp h).2 (by norm_num : (0:ℝ)≤10000)).trans
    (he.trans (mul_le_mul_of_nonneg_left bound_two.1 (Nat.cast_nonneg _)))
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  norm_num only [Nat.cast_ofNat] at hc
  rw [← log_inv, inv_div]
  rw [div_le_div_iff₀ ltwo (by norm_num)]
  apply le_of_mul_le_mul_left _ D_pos
  linarith only [hc]

lemma segment {x y : ℝ} {p a b : ℕ} (hx : 2⁻¹ ≤ x) (hy : y ≤ 1) (ho : x≤y)
    (hp : 0<p) (hu : p<1000)
    (e : 10000*up 1000 p ≤ a*down 2 1)
    (f : 10000*up 1000 (1000-p) ≤ b*down 2 1) :
    area y-area x ≤ (y-x)*((a:ℝ)/10000)+(b:ℝ)/10000*(branch y-branch x) := by
  have he : (p:ℝ)<1000 := by exact_mod_cast hu
  apply bound_segment hx hy ho (by positivity) ((div_lt_one (by norm_num)).mpr he)
    (bill_cap hp hu.le e)
  have hg : 1-(p:ℝ)/1000 = (↑(1000-p:ℕ):ℝ)/1000 := by
    rw [Nat.cast_sub hu.le,Nat.cast_ofNat,sub_div]
    norm_num
  rw [hg]
  exact bill_cap (by omega) (by omega) f

end E84.Arc
