import E84CountRate
import E84Protocol

open Finset Real
noncomputable section
namespace E84

def penalty (w : ℕ) := (1 + log w) / w

def power (n S : ℕ) := exp ((S:ℝ)*log 2/n)

lemma power_pos (n S : ℕ) : 0 < power n S := exp_pos _

lemma block_rate {k w : ℕ} (hk : 0<k) (hw : 0<w) :
    ((k*w:ℕ):ℝ)*log k - k*(1+log w) ≤ log (orbit (block k w)).card := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have h := orbit_rate (f:=block k w) (m:=w) (p:=fun _ => (k:ℝ)⁻¹)
    (Nat.mul_pos hk hw) (fun _ => inv_pos.mpr hk')
    (by simp [hk.ne']) (fun j => (mult_block j).le)
    (fun j => by rw [mult_block,Nat.cast_mul];field_simp)
  have he : (∑ _ : Fin k, negMulLog (k:ℝ)⁻¹) = log k := by
    rw [sum_const,card_fin,nsmul_eq_mul]
    simp only [negMulLog_def,log_inv]
    field_simp
  rw [he] at h
  exact h

lemma block_defect {k w : ℕ} (hk : 0<k) (hw : 0<w) :
    defect (orbit (block k w)).card (k*w) k (fun _ => (k:ℝ)⁻¹) * log 2 ≤
      ((k*w:ℕ):ℝ)*penalty w := by
  have hr := block_rate hk hw
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  simp only [defect,div_mul_cancel₀ _ ltwo.ne',sum_const,card_range,nsmul_eq_mul,
    penalty,log_inv,Nat.cast_mul]
  rw [← mul_assoc (k:ℝ) (k:ℝ)⁻¹,mul_inv_cancel₀ hk'.ne',one_mul,
      mul_assoc (k:ℝ) (w:ℝ) (_ / _),mul_div_cancel₀ _ hw'.ne']
  rw [Nat.cast_mul] at hr
  linarith only [hr]

/-- Finite converse for a complete rank universe grouped into k equal blocks. -/
theorem dense_block_lower {k w S B : ℕ} (hk : 0<k) (hw : 0<w)
    (h : Feasible (k*w) S B) :
    ((k*w:ℕ):ℝ)*κ*exp (-(S:ℝ)*log 2/((k*w:ℕ):ℝ)-penalty w) -
      w/(2*log 2) ≤ (B:ℝ) := by
  have hn : (0:ℝ)<(↑(k*w):ℝ) := by exact_mod_cast Nat.mul_pos hk hw
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hD := block_defect hk hw
  have h1 := finite_converse (letter_class hk hw) (orbit_ne _) (coarse_code h)
  have hq : (∑ _j ∈ range k, (k:ℝ)⁻¹ * (k:ℝ)⁻¹) = (k:ℝ)⁻¹ := by
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hk'.ne',one_mul]
  rw [hq] at h1
  have he : -(S:ℝ)*log 2/((k*w:ℕ):ℝ)-penalty w ≤
      -((S:ℝ)+defect (orbit (block k w)).card (k*w) k (fun _ => (k:ℝ)⁻¹))*log 2/((k*w:ℕ):ℝ) := by
    rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [hD]
  have h3 := (le_div_iff₀ hn).mp (le_trans
    (sub_le_sub (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) kappa_pos.le) le_rfl) h1)
  have hx : (k:ℝ)⁻¹ / (2*log 2) * ↑(k*w:ℕ) = (w:ℝ)/(2*log 2) := by
    rw [Nat.cast_mul]
    field_simp
    ring
  rw [sub_mul,hx] at h3
  have hcap : (1-((k:ℝ)⁻¹+(k:ℝ)⁻¹)/2)*B ≤ (B:ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  linarith only [h3,hcap]
end E84
