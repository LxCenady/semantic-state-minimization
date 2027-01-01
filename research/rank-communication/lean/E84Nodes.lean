import E84LogBounds
/-! Integer enclosures of -D g at rational nodes. -/
open Real
noncomputable section
namespace E84.Cert

def num (f : ℕ → ℕ → ℕ) (a b : ℕ) := a*f b a + (b-a)*f b (b-a)
def high (a b : ℕ) := up (b * up 2 1) (max a (num down a b))
def low (a b : ℕ) :=
  if num up a b ≤ b*down 2 1 then down (b*down 2 1) (num up a b) else 0

lemma neg_term {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    (↑(a*down b a):ℝ) ≤ (b:ℝ)*D*negMulLog ((a:ℝ)/b) ∧
      (b:ℝ)*D*negMulLog ((a:ℝ)/b) ≤ (↑(a*up b a):ℝ) := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans_le hb
  have he : (b:ℝ)*D*negMulLog ((a:ℝ)/b) = (a:ℝ)*(D*log ((b:ℝ)/a)) := by
    simp only [negMulLog_def,log_div ha'.ne' hb'.ne',log_div hb'.ne' ha'.ne']
    field_simp
    ring
  rw [he,Nat.cast_mul,Nat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left (bound ha hb).1 ha'.le,
    mul_le_mul_of_nonneg_left (bound ha hb).2 ha'.le⟩

lemma scaled {a b : ℕ} (ha : 0 < a) (hb : a < b) :
    (num down a b:ℝ) ≤ (b:ℝ)*(D*log 2)*H ((a:ℝ)/b) ∧
      (b:ℝ)*(D*log 2)*H ((a:ℝ)/b) ≤ (num up a b:ℝ) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans hb
  have e : 1-(a:ℝ)/b = (↑(b-a):ℝ)/b := by
    rw [Nat.cast_sub hb.le,sub_div,div_self hb'.ne']
  have ht := neg_term ha hb.le
  have hu := neg_term (Nat.sub_pos_of_lt hb) (Nat.sub_le b a)
  rw [H,← mul_assoc,mul_assoc _ (log 2) (_ / _),mul_div_cancel₀ _ ltwo.ne',
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,e,mul_add,num,num,Nat.cast_add,Nat.cast_add]
  exact ⟨add_le_add ht.1 hu.1,add_le_add ht.2 hu.2⟩

lemma node {a b : ℕ} (ha : 0<a) (hab : 2*a ≤ b) :
    (low a b:ℝ) ≤ -(D:ℝ)*g ((a:ℝ)/b) ∧ -(D:ℝ)*g ((a:ℝ)/b) ≤ (high a b:ℝ) := by
  have hb : a < b := by omega
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast ha.trans hb
  let x := (a:ℝ)/b
  have hx : 0 < x := div_pos ha' hb'
  have hx' : x < 1 := (div_lt_one hb').mpr (by exact_mod_cast hb)
  have hh := H_pos (x:=x) ⟨hx,hx'⟩
  have hh' := H_le x
  have hm := scaled ha hb
  have h2 : (1:ℝ) ≤ (down 2 1:ℝ) := by exact_mod_cast down_two
  have hlo : (0:ℝ)<↑(num up a b) := lt_of_lt_of_le
    (mul_pos (mul_pos hb' (mul_pos D_pos ltwo)) hh) hm.2
  have hfl : (↑(b*down 2 1):ℝ)*H x ≤ (num up a b:ℝ) := by
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      bound_two.1 hb'.le) hh.le) hm.2
  have hhi : (↑(max a (num down a b)):ℝ) ≤ (↑(b*up 2 1):ℝ)*H x := by
    rw [Nat.cast_max,Nat.cast_mul]
    refine le_trans (max_le ?_ hm.1) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bound_two.2 hb'.le) hh.le)
    have hx2 : x ≤ 2⁻¹ := by
      rw [show x = (a:ℝ)/b from rfl,div_le_iff₀ hb']
      linarith [show 2*(a:ℝ) ≤ b by exact_mod_cast hab]
    have h1 := H_line hx.le hx2
    calc
      _ = (b:ℝ) * x := (mul_div_cancel₀ _ hb'.ne').symm
      _ ≤ (b:ℝ)*H x := mul_le_mul_of_nonneg_left (by linarith) hb'.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb'.le
        (h2.trans bound_two.1)) hh.le
  have he : -(D:ℝ)*g x = (D:ℝ)*log (H x)⁻¹ := by simp [g,log_inv]
  change _ ≤ -(D:ℝ)*g x ∧ -(D:ℝ)*g x ≤ _
  rw [he]
  constructor
  · rw [low]
    split
    next hc =>
      have hN : 0 < num up a b := by exact_mod_cast hlo
      refine (bound hN hc).1.trans (mul_le_mul_of_nonneg_left (log_le_log
        (div_pos (by exact_mod_cast (hN.trans_le hc)) hlo) ?_) D_pos.le)
      rw [div_le_iff₀ hlo,inv_mul_eq_div,le_div_iff₀ hh]
      exact hfl
    next =>
      rw [Nat.cast_zero]
      exact mul_nonneg D_pos.le (log_nonneg (one_le_inv₀ hh |>.mpr hh'))
  · have hp : 0 < max a (num down a b) := ha.trans_le (le_max_left _ _)
    have hp' : (0:ℝ)<↑(max a (num down a b)) := by exact_mod_cast hp
    have hc : max a (num down a b) ≤ b*up 2 1 := by
      exact_mod_cast (hhi.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hh'))
    exact le_trans (mul_le_mul_of_nonneg_left (log_le_log (inv_pos.mpr hh)
      ((le_div_iff₀ hp').mpr (by rw [inv_mul_eq_div,div_le_iff₀ hh];exact hhi))) D_pos.le)
      (bound hp hc).2
end E84.Cert
