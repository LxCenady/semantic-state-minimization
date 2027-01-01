import E84LowerLimit
open Filter Topology Real
noncomputable section
namespace E84

def scale (S : ℕ → ℕ) (n : ℕ) := power n (S n)
def width (S : ℕ → ℕ) (s : ℕ) (c : ℝ) (n : ℕ) :=
  (⌊c/(rate S n*s)⌋₊+1)*s
def rows (w n : ℕ) : ℕ := n/w+1
def pad (w n : ℕ) : ℕ := rows w n*w

variable {S w : ℕ → ℕ} {s : ℕ} {c : ℝ}

lemma rate_nn (S : ℕ → ℕ) (n : ℕ) : 0 ≤ rate S n :=
  div_nonneg (power_pos _ _).le (Nat.cast_nonneg _)
lemma rate_pos (S : ℕ → ℕ) {n : ℕ} (hn : 0<n) : 0 < rate S n :=
  div_pos (power_pos _ _) (by exact_mod_cast hn)
lemma width_pos (S : ℕ → ℕ) (hs : 0<s) (c : ℝ) (n : ℕ) : 0 < width S s c n :=
  Nat.mul_pos (Nat.succ_pos _) hs
lemma width_dvd (S : ℕ → ℕ) (s : ℕ) (c : ℝ) (n : ℕ) : s ∣ width S s c n := dvd_mul_left _ _

lemma rounded_width (hc : 0<c) (hs : 0<s) (h : Tendsto (rate S) atTop (𝓝 0)) :
    Tendsto (fun n => rate S n * width S s c n) atTop (𝓝 c) := by
  have hb := (h.mul_const (s:ℝ)).const_add c
  rw [zero_mul,add_zero] at hb
  have hb' : ∀ᶠ n in atTop,
      c ≤ rate S n * width S s c n ∧
      rate S n * width S s c n ≤ c + rate S n*s := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := mul_pos (rate_pos S hn) (show (0:ℝ)<s by exact_mod_cast hs)
    have ht := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (c/(rate S n*s)))
    have hu := (le_div_iff₀ hp).mp (Nat.floor_le (div_pos hc hp).le)
    unfold width
    push_cast
    constructor <;> linarith only [ht,hu]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (hb'.mono (fun _ h => h.1)) (hb'.mono (fun _ h => h.2))

lemma grows (hc : 0<c) (h : Tendsto (rate S) atTop (𝓝 0))
    (hw : Tendsto (fun n => rate S n*w n) atTop (𝓝 c)) : Tendsto w atTop atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  have h1 := h.mul_const (i:ℝ)
  rw [zero_mul] at h1
  obtain ⟨y,hy,hc'⟩ := exists_between hc
  filter_upwards [(tendsto_order.mp h1).2 y hy,(tendsto_order.mp hw).1 y hc',
    eventually_gt_atTop 0] with n he hu hn
  exact_mod_cast (le_of_mul_le_mul_left ((he.trans hu).le) (rate_pos S hn))

lemma pad_lo {w n : ℕ} (hw : 0<w) : n ≤ pad w n := by
  rw [pad,rows,Nat.succ_mul]
  exact (Nat.lt_div_mul_add hw).le
lemma pad_hi (w n : ℕ) : pad w n ≤ n+w := by
  rw [pad,rows,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self n w) w

lemma squeeze_pad {v : ℕ → ℝ} (hv : ∀ n,0 ≤ v n)
    (hw : ∀ n,0<w n) (h : Tendsto (fun n => w n*v n) atTop (𝓝 0)) :
    Tendsto (fun n => ((pad (w n) n:ℝ)-n)*v n) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast pad_lo (n:=n) (hw n))) (hv n))
    (fun n => mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add'.mpr (by exact_mod_cast pad_hi (w n) n)) (hv n)) h

lemma pad_ratio (hm : Tendsto (scale S) atTop atTop)
    (hw : ∀ n,0<w n) (h : Tendsto (fun n => rate S n * w n) atTop (𝓝 c)) :
    Tendsto (fun n => (pad (w n) n:ℝ)/n) atTop (𝓝 1) := by
  have hu := h.div_atTop hm
  have ht : Tendsto (fun n => (w n:ℝ)*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    apply hu.congr
    intro n
    simp only [scale,rate]
    have he := power_pos n (S n)
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ he.ne',div_eq_mul_inv]
  have he := (squeeze_pad (v:=fun n => (n:ℝ)⁻¹) (fun _ => by positivity) hw ht).add_const 1
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [sub_mul,mul_inv_cancel₀ hn'.ne',sub_add_cancel,div_eq_mul_inv]

lemma pad_tax (hm : Tendsto (scale S) atTop atTop)
    (hw : ∀ n,0<w n) (h : Tendsto (fun n => rate S n * w n) atTop (𝓝 c)) :
    Tendsto (fun n => ((pad (w n) n:ℝ)-n)*(log (scale S n)/n)) atTop (𝓝 0) := by
  have hu := h.mul (log_sublinear.comp hm)
  rw [mul_zero] at hu
  refine squeeze_pad (fun n => div_nonneg (log_nonneg (power_ge_one _ _)) (Nat.cast_nonneg _)) hw ?_
  apply hu.congr
  intro n
  have he := power_pos n (S n)
  simp only [Function.comp_apply,scale,rate]
  rw [div_mul_eq_mul_div,div_mul_div_comm,mul_assoc (power _ _),mul_comm (n:ℝ),mul_div_mul_left _ _ he.ne']
  ring
end E84
