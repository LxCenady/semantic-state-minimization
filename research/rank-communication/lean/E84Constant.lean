import E84Certificate
/-! A proof by kernel reduction, independent of any floating point evaluator. -/
open Real
noncomputable section
namespace E84.Cert

theorem checked {n a b c : ℕ} (hn : 0<n) (ha : 0<a) (hb : 0<b) (hac : a≤c) (hbc : b≤c)
    (h1 : let t := 2*n^3; t*up c b ≤ accum (bot t) n)
    (h2 : let t := 2*n^3; accum (top t) n ≤ t*down c a) :
    (a:ℝ)/c ≤ κ ∧ κ ≤ (b:ℝ)/c := by
  let t := 2*n^3
  have ht : (0:ℝ)<t := by unfold t;positivity
  have hc' : (0:ℝ)<c := by exact_mod_cast (ha.trans_le hac)
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hg := cubature hn
  have hlow : (t:ℝ)*D*log ((c:ℝ)/b) ≤ -(t:ℝ)*D*log κ := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (bound hb hbc).2 ht.le)
      (le_trans (by exact_mod_cast h1 : (t:ℝ)*up c b ≤ (accum (bot t) n:ℝ)) hg.1)
  have hhigh : -(t:ℝ)*D*log κ ≤ (t:ℝ)*D*log ((c:ℝ)/a) := by
    rw [mul_assoc (t:ℝ)]
    exact le_trans hg.2 (le_trans (by exact_mod_cast h2 :
      (accum (top t) n:ℝ) ≤ (t:ℝ)*down c a) (mul_le_mul_of_nonneg_left (bound ha hac).1 ht.le))
  rw [log_div hc'.ne' hb'.ne'] at hlow
  rw [log_div hc'.ne' ha'.ne'] at hhigh
  rw [← log_le_log_iff (div_pos ha' hc') kappa_pos,
      ← log_le_log_iff kappa_pos (div_pos hb' hc'), log_div ha'.ne' hc'.ne',log_div hb'.ne' hc'.ne']
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos ht D_pos)
    linarith only [hhigh]
  · apply le_of_mul_le_mul_left _ (mul_pos ht D_pos)
    linarith only [hlow]

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
private theorem lower_eval :
    let t := 2*192^3; t*up 100000 62982 ≤ accum (bot t) 192 := by decide +kernel

private theorem upper_eval :
    let t := 2*192^3; accum (top t) 192 ≤ t*down 100000 62976 := by decide +kernel

/-- This encloses the analytic constant in the single four-decimal bin 0.6298. -/
theorem kappa_decimal : (0.62976:ℝ) ≤ κ ∧ κ ≤ (0.62982:ℝ) := by
  have h := checked (n:=192) (a:=62976) (b:=62982) (c:=100000)
    (by decide) (by decide) (by decide) (by decide) (by decide) lower_eval upper_eval
  norm_num at h ⊢
  exact h
end E84.Cert
