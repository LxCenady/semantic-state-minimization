import E84Subdivision
import E84Grid
open Real Finset Filter Topology
noncomputable section
namespace E84.Grid

variable {h d : ℕ} {L : ℝ}

def form (r : Split (h+h) d) : Shape d where
  denom := r.denom
  mass := r.num
  p := r.p
  q := fun i => center (r.j i)
  den := r.den
  positive := r.positive
  norm := r.norm
  exact_mass := r.realized
  inside := fun _ => Grid.inside _
  side := by
    intro j
    by_cases hj : (r.j j).val < h
    · have he := center_left (r.j j) hj
      exact Or.inl ⟨he.2,(r.before j).trans he.1.ge⟩
    have he := center_right (r.j j) (le_of_not_gt hj)
    exact Or.inr ⟨he.2,(r.after j).trans he.1.ge⟩

def nsplit (L : ℝ) (i : Fin (h+h)) := ⌈L/(((h+h:ℕ):ℝ)*H (center i))⌉₊

lemma nsplit_pos (hp : 0<L) (i : Fin (h+h)) : 0<nsplit L i := by
  have he : (0:ℝ)<((h+h:ℕ):ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact Nat.ceil_pos.mpr (div_pos hp (mul_pos he (H_pos (inside i))))

lemma bounds {r : Split (h+h) d} (hp : 0<L) (hr : r.l=nsplit L)
    (i : Fin (h+h)) :
    L / ((h+h:ℕ):ℝ) ≤ (r.l i:ℝ)*H (center i) ∧
    (r.l i:ℝ)*H (center i) ≤ L / ((h+h:ℕ):ℝ)+1 := by
  have hq := H_pos (inside i)
  have hl : (r.l i:ℝ) = ↑⌈L/((h+h:ℕ):ℝ)/H (center i)⌉₊ := by rw [hr,nsplit,div_div]
  rw [hl]
  refine ⟨(div_le_iff₀ hq).mp (Nat.le_ceil _),?_⟩
  have hu := Nat.ceil_lt_add_one (div_nonneg (div_pos hp r.Kpos).le hq.le)
  have he := mul_le_mul_of_nonneg_right hu.le hq.le
  rw [add_mul,div_mul_cancel₀ _ hq.ne'] at he
  linarith only [he,H_le (center i)]

lemma cost (r : Split (h+h) d) (hp : 0<L) (hr : r.l=nsplit L) :
    (form r).C ≤ L+((h+h:ℕ):ℝ) := by
  have hk := r.Kpos
  refine (le_of_eq (r.push (fun i => H (center i)))).trans ?_
  have h1 := sum_le_sum (s:=univ) (fun i _ => (bounds hp hr i).2)
  rw [sum_const,card_fin,nsmul_eq_mul,mul_add,mul_div_cancel₀ _ hk.ne',mul_one] at h1
  exact h1

lemma entropy_eq (r : Split (h+h) d) :
    (form r).A = (∑ i,log (((h+h:ℕ):ℝ)*r.l i))/((h+h:ℕ):ℝ) := by
  refine (r.push (fun i => negMulLog (r.mass i))).trans ?_
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [negMulLog_def,← mul_assoc,mul_neg,r.normalized]
  rw [Split.mass,log_inv]
  ring

lemma entropy (r : Split (h+h) d) (hp : 0<L) (hr : r.l=nsplit L) :
    log L - mean h ≤ (form r).A := by
  have hk := r.Kpos
  have ht (i : Fin (h+h)) :
      log L - g (center i) ≤ log (((h+h:ℕ):ℝ)*r.l i) := by
    have e := (div_le_iff₀ hk).mp (bounds hp hr i).1
    have hq := H_pos (inside i)
    have he := log_le_log hp e
    rw [log_mul (mul_pos (r.Lpos i) hq).ne' hk.ne',log_mul (r.Lpos i).ne' hq.ne'] at he
    rw [g,log_mul hk.ne' (r.Lpos i).ne']
    linarith only [he]
  have h1 := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [sum_sub_distrib,sum_const,card_fin,nsmul_eq_mul] at h1
  rw [entropy_eq,mean,le_div_iff₀ hk,sub_mul,div_mul_cancel₀ _ hk.ne',mul_comm (log L)]
  exact h1

/-- Finite rational alphabets with an explicit, two-parameter bound. -/
theorem design (hh : 0<h) (hp : 0<L) :
    ∃ d, ∃ r : Shape d, r.C*exp (-r.A) ≤
        (1+((h+h:ℕ):ℝ)/L)*exp (log κ+penalty h) := by
  obtain ⟨d,r,hr⟩ := split_exists (show 0<h+h by omega) (nsplit_pos hp)
  refine ⟨d,form r,?_⟩
  have he : -(form r).A ≤ log κ+penalty h-log L := by
    linarith only [entropy r hp hr,mean_le hh]
  have hc := mul_le_mul (cost r hp hr) (exp_le_exp.mpr he)
    (exp_pos _).le (by positivity)
  refine hc.trans (le_of_eq ?_)
  rw [exp_sub,exp_log hp]
  field_simp

/-- The geometric mean can be approached without irrational counts or any
interchange of the block-size limit with the grid-size limit. -/
theorem approach {a : ℝ} (ha : κ<a) :
    ∃ d, ∃ r : Shape d, r.C*exp (-r.A) < a := by
  have ht := (penalty_zero.const_add (log κ)).rexp
  rw [add_zero,exp_log kappa_pos] at ht
  obtain ⟨h,he,hh⟩ := ((tendsto_order.mp ht).2 a ha |>.and (eventually_gt_atTop 0)).exists
  let b := exp (log κ + penalty h)
  have hb : b<a := he
  have ht' := (((tendsto_id : Tendsto (fun x:ℝ => x) atTop atTop).const_div_atTop
    ((h+h:ℕ):ℝ)).const_add 1).mul_const b
  rw [add_zero,one_mul] at ht'
  obtain ⟨L,hl,hp⟩ := ((tendsto_order.mp ht').2 a hb |>.and (eventually_gt_atTop 0)).exists
  obtain ⟨d,r,hr⟩ := design hh hp
  exact ⟨d,r,hr.trans_lt hl⟩

end E84.Grid
