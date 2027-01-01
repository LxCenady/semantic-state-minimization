import E84Shape

/-! Exact entropy cost of the edges of a uniform rank interval shifted by
independent noise. This removes the raw alphabet cost log (k+d) on the
family-density side. No restriction d ≤ k is needed. -/
open Finset Real
noncomputable section
namespace E84.Shape
variable {d k : ℕ} (r : Shape d)

def cdf (t : ℕ) := ∑ j : Fin d, if j.val<t then r.p j else 0
lemma cdf_zero : r.cdf 0 = 0 := by simp [cdf]
lemma cdf_end {t : ℕ} (h : d≤t) : r.cdf t = 1 := by
  simp [cdf,show ∀ j : Fin d, j.val<t from fun j => j.isLt.trans_le h,r.norm]
lemma cdf_mono : Monotone r.cdf := by
  intro s t h
  exact sum_le_sum fun j _ => by
    have := r.positive j
    split_ifs <;> first | exact le_rfl | omega | positivity
lemma cdf_unit (t : ℕ) : r.cdf t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact r.cdf_zero ▸ r.cdf_mono (Nat.zero_le t)
  · exact (r.cdf_mono (Nat.le_add_right t d)).trans_eq (r.cdf_end (by omega))

lemma cdf_price (j : Fin d) : H (r.cdf (j.val+1)) ≤ H (r.q j) := by
  have hz := r.cdf_unit (j.val+1)
  rcases r.side j with h|h
  · have e : r.cdf (j.val+1) ≤ r.q j := by
      simpa only [cdf,Nat.lt_succ_iff,Fin.le_def] using h.2
    have he : r.q j ≤ 2⁻¹ := by simpa using h.1
    exact H_mono ⟨hz.1,e.trans he⟩ ⟨(r.inside j).1.le,he⟩ e
  · have e : 1 ≤ r.cdf (j.val+1)+(1-r.q j) := by
      refine le_trans ?_ (add_le_add le_rfl h.2)
      rw [← r.norm,cdf,← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      have := r.positive i
      split_ifs <;> first | linarith only [this] | omega
    have he : 2⁻¹ ≤ r.q j := by simpa using h.1
    have hb : r.q j ≤ r.cdf (j.val+1) := by linarith
    exact H_anti ⟨he,(r.inside j).2.le⟩ ⟨he.trans hb,hz.2⟩ hb

def band (k y : ℕ) := r.cdf (y+1) - r.cdf (y+1-k)
lemma band_unit (k y : ℕ) : r.band k y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (r.cdf_mono (Nat.sub_le ..)),(sub_le_self _ (r.cdf_unit _).1).trans (r.cdf_unit _).2⟩

lemma ends (k : ℕ) (f : ℝ → ℝ) :
    (∑ i ∈ range (k+d), f (r.cdf (i+1))) =
    (∑ i : Fin d,f (r.cdf (i.val+1))) + k*f 1 := by
  rw [Nat.add_comm k d,sum_range_add,Fin.sum_univ_eq_sum_range (fun i => f (r.cdf (i+1)))]
  congr 1
  rw [show (∑ i ∈ range k,f (r.cdf (d+i+1))) = ∑ _i ∈ range k,f 1 from
    sum_congr rfl fun i _ => by rw [r.cdf_end (by omega)],sum_const,card_range,nsmul_eq_mul]

lemma starts (k : ℕ) (f : ℝ → ℝ) :
    (∑ i ∈ range (k+d), f (r.cdf (i+1-k))) =
    k*f 0 + (∑ i : Fin d,f (r.cdf (i.val+1))) := by
  rw [sum_range_add,Fin.sum_univ_eq_sum_range (fun i => f (r.cdf (i+1)))]
  congr 1
  · rw [show (∑ i ∈ range k,f (r.cdf (i+1-k))) = ∑ _i ∈ range k,f 0 from
      sum_congr rfl fun i hi => by rw [Nat.sub_eq_zero_of_le (mem_range.mp hi),r.cdf_zero],
      sum_const,card_range,nsmul_eq_mul]
  · exact sum_congr rfl fun i _ => by rw [show k+i+1-k=i+1 by omega]

lemma band_sum (k : ℕ) : ∑ i : Fin (k+d),r.band k i.val = k := by
  rw [Fin.sum_univ_eq_sum_range (r.band k),band_sum_aux]
where
  band_sum_aux : ∑ i ∈ range (k+d),r.band k i = (k:ℝ) := by
    simp only [band,sum_sub_distrib]
    rw [r.ends k (fun x => x),r.starts k (fun x => x)]
    simp

lemma two_ends {x y : ℝ} (hy : 0≤y) (h : y≤x) (hx : x≤1) :
    negMulLog (x-y) ≤ negMulLog x + negMulLog (1-y) := by
  by_cases he : x-y=1
  · rw [show x=1 by linarith,show y=0 by linarith]
    simp
  let a := (1-x)/(1-(x-y))
  let b := y/(1-(x-y))
  have hp : 0<1-(x-y) := sub_pos.mpr (lt_of_le_of_ne (by linarith) he)
  have ha : 0≤a := div_nonneg (by linarith) hp.le
  have hb : 0≤b := div_nonneg hy hp.le
  have eq : a+b=1 := by unfold a b; field_simp; ring
  have h1 : a*(x-y) + b*1 = x := by unfold a b; field_simp; ring
  have h2 : b*(x-y) + a*1 = 1-y := by unfold a b; field_simp; ring
  have hv := concaveOn_negMulLog.2 (show x-y ∈ Set.Ici (0:ℝ) from sub_nonneg.mpr h)
    (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ)≤1))
  have e := hv ha hb eq
  have f := hv hb ha ((add_comm b a).trans eq)
  simp only [smul_eq_mul,h1,h2,negMulLog_one,mul_zero,add_zero] at e f
  linarith only [e,f,congrArg (fun z => z*negMulLog (x-y)) eq]

theorem band_price (k : ℕ) :
    ∑ i : Fin (k+d),negMulLog (r.band k i.val) ≤ r.C*log 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => negMulLog (r.band k i))]
  refine (sum_le_sum (s:=range (k+d)) (fun i _ =>
    two_ends (r.cdf_unit (i+1-k)).1 (r.cdf_mono (Nat.sub_le _ _)) (r.cdf_unit _).2)).trans ?_
  rw [sum_add_distrib,r.ends k negMulLog,r.starts k (fun x => negMulLog (1-x))]
  simp only [negMulLog_one,sub_zero,mul_zero,add_zero,zero_add]
  rw [← sum_add_distrib,C,sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (r.cdf_price j) ltwo.le
  rw [H,div_mul_cancel₀ _ ltwo.ne',binEntropy_eq_negMulLog_add_negMulLog_one_sub] at h
  exact h
end E84.Shape
