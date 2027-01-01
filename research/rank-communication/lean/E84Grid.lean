import E84LowerLimit
import E84Quadrature
open Real MeasureTheory Finset intervalIntegral
noncomputable section
namespace E84.Grid

def v (h i : ℕ) := (i:ℝ)/(2*h)

variable {h : ℕ}

lemma vmax (hh : 0<h) : v h h=2⁻¹ := by
  have e : (0:ℝ)<h := by exact_mod_cast hh
  unfold v
  field_simp
  ring

lemma vmono (h : ℕ) : Monotone (v h) := fun _ _ hi =>
  div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)

lemma right_sum (hh : 0<h) :
    (∑ i ∈ range h,g (v h (i+1)))/(h:ℝ) ≤ log κ + penalty h := by
  let f := fun i => if i=0 then -(1+log (h:ℝ)) else g (v h i)
  have eh : (0:ℝ)<h := by exact_mod_cast hh
  have ep : 0 < v h 1 := by unfold v; positivity
  have em : v h 1 ≤ 2⁻¹ := (vmono h (show 1≤h from hh)).trans (vmax hh).le
  have h0 : v h 0=0 := by simp [v]
  have hm := vmono h
  have ec : ∀ i ∈ range h, f i ≤ 2*h*(∫ x in v h i..v h (i+1), g x) := by
    intro i hi
    have ub := (hm (show i+1 ≤ h from mem_range.mp hi)).trans (vmax hh).le
    by_cases ei : i=0
    · subst i
      unfold f
      rw [h0,if_pos rfl]
      have hl : (h:ℝ)⁻¹ ≤ H (v h 1) := by
        refine le_trans ?_ (H_line ep.le em)
        unfold v
        push_cast
        exact le_of_eq (by field_simp)
      have he := log_le_log (inv_pos.mpr eh) hl
      rw [log_inv] at he
      have hu := mul_le_mul_of_nonneg_left (first_cell ep (by linarith)) (show (0:ℝ) ≤ 2*h by positivity)
      rw [← mul_assoc,show (2:ℝ)*h*v h 1=1 by unfold v; push_cast; field_simp] at hu
      change -(1 + log h) ≤ 2*h*(∫ x in (0:ℝ)..v h 1,g x)
      change -log h ≤ g (v h 1) at he
      linarith only [hu,he]
    have el : 0 < v h i := ep.trans_le (hm (Nat.pos_of_ne_zero ei))
    have ex := hm (Nat.le_succ i)
    have hi' := integral_mono_on (a:=v h i) (b:=v h (i+1)) ex
      (_root_.intervalIntegrable_const (c:=g (v h i)))
      (E84.int_sub el.le ex (by linarith)) (fun x hx =>
      log_le_log (H_pos ⟨el, by linarith⟩)
        (H_mono ⟨el.le,ex.trans ub⟩ ⟨el.le.trans hx.1,hx.2.trans ub⟩ hx.1))
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi'
    have hi'' := mul_le_mul_of_nonneg_left hi' (show (0:ℝ)≤2*h by positivity)
    rw [← mul_assoc,show (2:ℝ)*h*(v h (i+1)-v h i)=1 by unfold v; push_cast;field_simp,
      one_mul] at hi''
    simpa only [f,if_neg ei] using hi''
  have es := sum_le_sum ec
  rw [← mul_sum,sum_integral_adjacent_intervals,h0,vmax hh] at es
  · have et := sum_range_sub f h
    rw [sum_sub_distrib,show f h=0 by simp [f,hh.ne',vmax hh,g],show f 0= -(1+log h) by simp [f]] at et
    simp only [f,Nat.succ_ne_zero,if_false] at et es
    rw [penalty,g_half,div_le_iff₀ eh,add_mul,div_mul_cancel₀ _ eh.ne']
    linarith only [et,es]
  · intro i hi
    exact E84.int_sub (h0 ▸ hm (Nat.zero_le i)) (hm (Nat.le_succ i))
      ((hm hi).trans (by rw [vmax hh]; norm_num))

def center {h : ℕ} (i : Fin (h+h)) :=
  if i.val<h then v h (i.val+1) else v h i.val

lemma center_left (i : Fin (h+h)) (hi : i.val<h) :
    center i = ((i.val:ℝ)+1)/((h+h:ℕ):ℝ) ∧ center i ≤ 1/2 := by
  rw [center,if_pos hi]
  exact ⟨by unfold v; push_cast;rw [two_mul],
    (vmono h (show i.val+1≤h from hi)).trans (by rw [vmax (by omega)]; norm_num)⟩

lemma center_right (i : Fin (h+h)) (hi : h ≤ i.val) :
    1 - center i = (((h+h:ℕ):ℝ) - i.val)/((h+h:ℕ):ℝ) ∧ 1/2 ≤ center i := by
  rw [center,if_neg (Nat.not_lt.mpr hi)]
  have hh : 0<h := by omega
  have h' : (0:ℝ)<h := by exact_mod_cast hh
  refine ⟨?_,le_trans ?_ (vmono h hi)⟩
  · unfold v
    push_cast
    rw [two_mul]
    field_simp
  · rw [vmax hh]; norm_num

lemma inside (i : Fin (h+h)) : center i ∈ Set.Ioo (0:ℝ) 1 := by
  have hh : (0:ℝ)<((h+h:ℕ):ℝ) := by
    have hi := i.isLt
    exact_mod_cast (show 0<h+h by omega)
  by_cases hi : i.val<h
  · obtain ⟨he,hl⟩ := center_left i hi
    exact ⟨he.symm ▸ (by positivity : (0:ℝ)<((i.val:ℝ)+1)/((h+h:ℕ):ℝ)),by linarith⟩
  obtain ⟨he,hl⟩ := center_right i (le_of_not_gt hi)
  have hlt : (i.val:ℝ) < ((h+h:ℕ):ℝ) := by exact_mod_cast i.isLt
  exact ⟨by linarith,sub_pos.mp (he.symm ▸ div_pos (sub_pos.mpr hlt) hh)⟩

lemma reflected (i : Fin h) :
    g (center (Fin.natAdd h i))=g (v h (i.rev.val+1)) := by
  rw [← g_symm (center _),(center_right _ (by simp)).1]
  have he : (i.rev.val+1:ℕ) = h-i.val := by rw [Fin.val_rev];omega
  rw [he,v,Nat.cast_sub i.isLt.le,show (Fin.natAdd h i).val=h+i.val from rfl]
  push_cast
  rw [two_mul,show (h:ℝ)+h-(h+i.val)=h-i.val by ring]

def mean (h : ℕ) := (∑ i : Fin (h+h),g (center i)) / ((h+h:ℕ):ℝ)

theorem mean_le (hh : 0<h) : mean h ≤ log κ + penalty h := by
  have hel := Equiv.sum_comp (Fin.revPerm (n:=h)) (fun i : Fin h => g (v h (i.val+1)))
  change (∑ i : Fin h,g (v h (i.rev.val+1))) = _ at hel
  have hl : ∀ i : Fin h, g (center (Fin.castAdd h i)) = g (v h (i.val+1)) := by
    intro i
    simp [center,i.isLt]
  rw [mean,Fin.sum_univ_add]
  simp only [hl,reflected,hel]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (v h (i+1))) h]
  refine le_trans (le_of_eq ?_) (right_sum hh)
  push_cast
  rw [← two_mul,← two_mul]
  exact mul_div_mul_left _ _ (by norm_num)
end E84.Grid
