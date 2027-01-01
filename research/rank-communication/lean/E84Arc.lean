import E84Kappa

/-! The actual level curve in Andoni–Dallant–Kozma–Yu (2026), §4,
σ = 1/2. All definitions use entropy in bits. -/
open Real Filter Topology Set
noncomputable section
namespace E84.Arc

abbrev Half := Icc (0:ℝ) 2⁻¹
abbrev UnitSeg := Icc (0:ℝ) 1
abbrev Tail := Icc (2⁻¹:ℝ) 1

lemma strict : StrictMonoOn H Half := fun _ hx _ hy h =>
  div_lt_div_of_pos_right (binEntropy_strictMonoOn hx hy h) ltwo

def forward (x : Half) : UnitSeg :=
  ⟨H x.val,H_nonneg ⟨x.property.1,x.property.2.trans (by norm_num)⟩,H_le _⟩

def iso : Half ≃o UnitSeg := by
  refine StrictMono.orderIsoOfSurjective forward
    (fun x y h => strict x.property y.property h) ?_
  intro y
  have h := intermediate_value_Icc (by norm_num : (0:ℝ)≤2⁻¹) cont_H.continuousOn
  rw [H_zero,H_half] at h
  obtain ⟨x,hx,he⟩ := h y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

def invH (y : ℝ) := if h : y ∈ UnitSeg then (iso.symm ⟨y,h⟩).val else 0

lemma inv_spec {y : ℝ} (hy : y ∈ UnitSeg) :
    invH y ∈ Half ∧ H (invH y)=y := by
  rw [invH,dif_pos hy]
  exact ⟨(iso.symm ⟨y,hy⟩).property,congrArg Subtype.val (iso.apply_symm_apply ⟨y,hy⟩)⟩

lemma inv_cont : ContinuousOn invH UnitSeg := by
  rw [continuousOn_iff_continuous_restrict]
  have he : UnitSeg.restrict invH = fun x => (iso.symm x).val := by
    funext x
    simp [Set.restrict,invH,x.property]
  rw [he]
  exact continuous_subtype_val.comp iso.symm.continuous

def slope (x : ℝ) := (log (1-x)-log x)/log 2

lemma at_H {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt H (slope x) x :=
  (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).div_const _

lemma inv_at {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt invH (slope (invH y))⁻¹ y ∧ 0<slope (invH y) := by
  obtain ⟨hx,e⟩ := inv_spec (Ioo_subset_Icc_self hy)
  have hl : 0 < invH y := lt_of_le_of_ne hx.1 fun h => by
    rw [← h,H_zero] at e
    exact hy.1.ne e
  have hr : invH y < 2⁻¹ := lt_of_le_of_ne hx.2 fun h => by
    rw [h,H_half] at e
    exact hy.2.ne' e
  have hs : 0<slope (invH y) := div_pos
    (sub_pos.mpr (log_lt_log hl (by linarith only [hr]))) ltwo
  have ho : UnitSeg ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  refine ⟨HasDerivAt.of_local_left_inverse (inv_cont.continuousAt ho)
    (at_H ⟨hl,hr.trans (by norm_num)⟩) hs.ne' ?_,hs⟩
  filter_upwards [ho] with z hz
  exact (inv_spec hz).2

/-- The lower branch y in [0,1/2] with H(x)+H(y)=1. -/
def branch (x : ℝ) := invH (1-H x)

lemma into {x : ℝ} (hx : x∈Tail) : 1-H x ∈ UnitSeg :=
  ⟨sub_nonneg.mpr (H_le _),sub_le_self _ (H_nonneg ⟨le_trans (by norm_num) hx.1,hx.2⟩)⟩

lemma spec {x : ℝ} (hx : x∈Tail) : branch x ∈ Half ∧ H x + H (branch x)=1 := by
  obtain ⟨a,b⟩ := inv_spec (into hx)
  exact ⟨a,by rw [branch,b,add_sub_cancel]⟩

lemma begin_eq : branch 2⁻¹=0 := by
  obtain ⟨h,he⟩ := spec (show (2⁻¹:ℝ) ∈ Tail from ⟨le_rfl,by norm_num⟩)
  apply strict.injOn h (by norm_num [Half])
  rw [H_half] at he
  rw [H_zero]
  linarith only [he]

lemma end_eq : branch 1=2⁻¹ := by
  obtain ⟨h,he⟩ := spec (show (1:ℝ) ∈ Tail from ⟨by norm_num,le_rfl⟩)
  apply strict.injOn h (by norm_num [Half])
  rw [H_one] at he
  rw [H_half]
  linarith only [he]

lemma branch_cont : ContinuousOn branch Tail :=
  inv_cont.comp (continuous_const.sub cont_H).continuousOn (fun _ hx => into hx)

lemma interior {x : ℝ} (hx : x ∈ Ioo (2⁻¹:ℝ) 1) :
    HasDerivAt branch (deriv branch x) x ∧ 0 < deriv branch x := by
  have h0 : 0<x := lt_trans (by norm_num) hx.1
  have h1 : H x<1 := by
    rw [← H_half]
    exact div_lt_div_of_pos_right (binEntropy_strictAntiOn
      ⟨le_rfl,by norm_num⟩ (Ioo_subset_Icc_self hx) hx.1) ltwo
  have hs : slope x < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr (log_lt_log (sub_pos.mpr hx.2) (by linarith only [hx.1]))) ltwo
  have hy : 1-H x ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr h1,sub_lt_self _ (H_pos ⟨h0,hx.2⟩)⟩
  have h := inv_at hy
  have hd := h.1.comp x ((at_H ⟨h0,hx.2⟩).const_sub 1)
  have he : deriv branch x = (slope (invH (1-H x)))⁻¹*(-slope x) := hd.deriv
  rw [he]
  exact ⟨hd,mul_pos (inv_pos.mpr h.2) (neg_pos.mpr hs)⟩

end E84.Arc
