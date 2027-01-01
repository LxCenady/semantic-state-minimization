import E84Heavy
import E84Design
open Real Filter Topology
noncomputable section
namespace E84.Sparse
variable {d k : ℕ} {σ : ℝ}

lemma overhead : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/log 2/n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) nat_inf
  have ht := ((log_sublinear.comp hi).mul
    ((nat_inf.const_div_atTop (1:ℝ)).const_add (1:ℝ))).div_const (log 2)
  rw [zero_mul,zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply]
  field_simp
  exact Or.inl (mul_comm ..)

lemma fixed (r : Shape d) (hk : 0<k) (hσ : r.C/k<σ) :
    exp (r.A-log k-r.C/k*log 2) ≤ best σ := by
  have hj : Tendsto (fun i:ℕ => r.denom*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ r.den) tendsto_id
  have hp : Tendsto (fun i:ℕ => k*(r.denom*i)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hk) hj
  have ht := (tendsto_const_nhds (x:=r.A-log k-r.C/k*log 2) (f:=atTop (α:=ℕ))).sub
    ((penalty_zero.comp hj).const_mul (d:ℝ))
  rw [mul_zero,sub_zero] at ht
  refine le_of_tendsto ht.rexp ?_
  have he := (overhead.comp hp).add_const (r.C/k)
  rw [zero_add] at he
  filter_upwards [(tendsto_order.mp he).2 σ hσ,eventually_gt_atTop 0] with i hi h0
  have hw := Nat.mul_pos r.den h0
  obtain ⟨F,hf,hg⟩ := block_witness r hk hw (dvd_mul_right _ _)
  apply le_trans (b:=density F)
  · exact hg
  apply le_csSup (show BddAbove (attainable σ) from ⟨_,bounded σ⟩)
  refine ⟨_,Nat.mul_pos hk hw,F,le_trans hf ?_,rfl⟩
  rw [add_div]
  have h : ((r.denom*i:ℕ):ℝ)*r.C / ((k*(r.denom*i):ℕ):ℝ)=r.C/k := by
    have hs : 0<((r.denom*i:ℕ):ℝ) := by exact_mod_cast hw
    rw [Nat.cast_mul k]
    rw [mul_comm (k:ℝ),mul_div_mul_left _ _ hs.ne']
  rw [h]
  exact hi.le

lemma finite_grid (h : ℕ) (hh : 0<h) (hp : 0<σ) :
    exp (log σ - (log κ + penalty h) - σ*log 2) ≤ best σ := by
  let K := ((h+h:ℕ):ℝ)
  have ht := (tendsto_const_nhds (x:=σ)).sub (nat_inf.const_div_atTop (K+1))
  rw [sub_zero] at ht
  refine le_of_tendsto (((ht.log hp.ne').sub_const (log κ+penalty h)).sub_const
    (σ*log 2)).rexp ?_
  filter_upwards [(tendsto_order.mp ht).1 0 hp,eventually_gt_atTop 0] with k hp' hk
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  let L := (σ-(K+1)/k)*k
  have hl : 0<L := mul_pos hp' hk'
  obtain ⟨d,s,hs⟩ := Grid.split_exists (show 0<h+h by omega)
    (Grid.nsplit_pos (h:=h) hl)
  have he : (Grid.form s).C/k < σ := by
    rw [div_lt_iff₀ hk']
    refine (Grid.cost s hl hs).trans_lt ?_
    change L+K < _
    unfold L
    rw [sub_mul,div_mul_cancel₀ _ hk'.ne']
    linarith
  refine le_trans ?_ (fixed _ hk he)
  apply exp_le_exp.mpr
  have bound := Grid.entropy s hl hs
  unfold L at bound
  rw [log_mul hp'.ne' hk'.ne'] at bound
  linarith only [bound,Grid.mean_le hh,mul_le_mul_of_nonneg_right he.le ltwo.le]

/-- A quantitative envelope for every positive log-size. -/
theorem band_lower (hp : 0<σ) : σ/κ*exp (-σ*log 2) ≤ best σ := by
  have ht := ((tendsto_const_nhds (x:=log σ)).sub
    (penalty_zero.const_add (log κ))).sub_const (σ*log 2)
  rw [add_zero] at ht
  have hh := le_of_tendsto ht.rexp (show ∀ᶠ h : ℕ in atTop,
    exp (log σ - (log κ + penalty h) - σ*log 2) ≤ best σ from
    (eventually_gt_atTop 0).mono fun h hh => finite_grid h hh hp)
  rw [sub_eq_add_neg _ (σ*log 2),exp_add,exp_sub,exp_log hp,exp_log kappa_pos,← neg_mul] at hh
  exact hh

end E84.Sparse
