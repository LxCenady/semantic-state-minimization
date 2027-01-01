import E84Nodes
import E84Quadrature
/-! Cubic nodes resolve the logarithmic endpoint. All rounding is outward. -/
open Real Finset intervalIntegral
noncomputable section
namespace E84.Cert

def bot (t i : ℕ) :=
  let a := i^3
  let b := (i+1)^3
  2*(b-a)*low (a+b) (2*t)
def top (t i : ℕ) :=
  let a := i^3
  let b := (i+1)^3
  (b-a)*(if a=0 then 2*(high b t + D) else high a t + high b t)

def accum (f : ℕ → ℕ) (n : ℕ) := Nat.rec (motive:=fun _ => ℕ) 0 (fun i s => s + f i) n

lemma sum_accum (f : ℕ → ℕ) (n : ℕ) :
    (accum f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ i h =>
    rw [show accum f (i+1) = accum f i + f i from rfl,Nat.cast_add,h,sum_range_succ]

theorem enclosure {a b t : ℕ} (hab : a < b) (ht : 2*b ≤ t) :
    let A := (a:ℝ)/t
    let B := (b:ℝ)/t
    let v := (-(t:ℝ)*D*2) * ∫ x in A..B, g x
    (↑(2*(b-a)*low (a+b) (2*t)):ℝ) ≤ v ∧
      v ≤ (↑((b-a)*(if a=0 then 2*(high b t + D) else high a t + high b t)):ℝ) := by
  let A := (a:ℝ)/t
  let B := (b:ℝ)/t
  have ht' : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have ha : 0 ≤ A := by unfold A; positivity
  have he : A < B := (div_lt_div_iff_of_pos_right ht').mpr (by exact_mod_cast hab)
  have hb' : B < 1 := (div_lt_one ht').mpr (by exact_mod_cast (show b<t by omega))
  have hd : (↑(b-a):ℝ) = t*(B-A) := by
    rw [Nat.cast_sub hab.le]
    unfold A B
    rw [mul_sub,mul_div_cancel₀ _ ht'.ne',mul_div_cancel₀ _ ht'.ne']
  have hp := mul_pos ht' D_pos
  dsimp only
  constructor
  · have m := (node (a:=a+b) (b:=2*t) (by omega) (by omega)).1
    rw [show ((↑(a+b):ℝ)/↑(2*t)) = (A+B)/2 by
      push_cast;unfold A B;rw [← add_div,div_div,mul_comm (2:ℝ)]] at m
    have e := mul_le_mul_of_nonneg_left m (mul_nonneg ht'.le (sub_nonneg.mpr he.le))
    have h := mul_le_mul_of_nonneg_left (E84.midpoint ha he.le hb'.le) hp.le
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,hd]
    change _ ≤ _ * ∫ x in A..B, g x
    linarith only [e,h]
  · have m := (node (a:=b) (b:=t) (by omega) ht).2
    change -(D:ℝ)*g B ≤ _ at m
    rw [Nat.cast_mul,hd]
    change (-(t:ℝ)*D*2)*(∫ x in A..B, g x) ≤ _
    by_cases hz : a = 0
    · have hz' : A = 0 := by simp [A,hz]
      have hb : 0 < B := ha.trans_lt he
      rw [if_pos hz,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,hz']
      have e := mul_le_mul_of_nonneg_left m (mul_pos ht' hb).le
      have h := mul_le_mul_of_nonneg_left (first_cell hb hb') hp.le
      linarith only [e,h]
    · have hA : 0 < A := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) ht'
      have ma := (node (a:=a) (b:=t) (Nat.pos_of_ne_zero hz) (by omega)).2
      change -(D:ℝ)*g A ≤ _ at ma
      rw [if_neg hz,Nat.cast_add]
      have e := mul_le_mul_of_nonneg_left (add_le_add ma m) (mul_pos ht' (sub_pos.mpr he)).le
      have h := mul_le_mul_of_nonneg_left (chord hA he.le hb') hp.le
      linarith only [e,h]

theorem cubature {n : ℕ} (hn : 0<n) :
    let t := 2*n^3
    (accum (bot t) n:ℝ) ≤ -(t:ℝ)*D*log κ ∧
      -(t:ℝ)*D*log κ ≤ (accum (top t) n:ℝ) := by
  let t := 2*n^3
  let v := fun i : ℕ => (↑(i^3):ℝ) / t
  let f := fun i => (-(t:ℝ)*D*2)*(∫ x in v i..v (i+1), g x)
  have hi : ∀ i ∈ range n, (bot t i:ℝ) ≤ f i ∧ f i ≤ (top t i:ℝ) := by
    intro i hi
    apply enclosure (a:=i^3) (b:=(i+1)^3) (t:=t)
    · exact Nat.pow_lt_pow_left (Nat.lt_succ_self i) (by decide)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) 3)
  have he : ∑ i ∈ range n, f i = -(t:ℝ)*D*log κ := by
    have ht : (0:ℝ)<t := by unfold t; positivity
    have h₀ : v 0 = 0 := by simp [v]
    have h₁ : v n = 2⁻¹ := by
      unfold v t
      push_cast
      field_simp
      ring
    have hm : Monotone v := fun i j hij => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_left hij 3) ht.le
    unfold f
    rw [← mul_sum,sum_integral_adjacent_intervals,h₀,h₁,g_half]
    · ring
    · intro i hi
      apply E84.int_sub
      · exact h₀ ▸ hm (Nat.zero_le i)
      · exact hm (Nat.le_succ i)
      · exact (hm (hi : i+1 ≤ n)).trans (by rw [h₁];norm_num)
  dsimp only
  rw [sum_accum,sum_accum,← he]
  exact ⟨sum_le_sum (fun i h => (hi i h).1),sum_le_sum (fun i h => (hi i h).2)⟩

end E84.Cert
