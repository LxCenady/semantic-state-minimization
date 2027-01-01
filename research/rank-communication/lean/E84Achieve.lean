import E84Prefix
import E84CountRate
open Real Finset
noncomputable section
namespace E84

lemma slack_factorial {N : ℕ} (hN : 0<N) :
    log (Nat.factorial N) < exp (2*log ((N:ℝ)+1)) := by
  have h : (0:ℝ)<N := by exact_mod_cast hN
  rw [two_mul,exp_add,exp_log (by positivity)]
  have hu := log_le_sub_one_of_pos h
  nlinarith [(log_fac_bounds N).2,mul_le_mul_of_nonneg_left hu h.le]

namespace Shape
variable {k w d S : ℕ}

def price (r : Shape d) (k w : ℕ) : ℝ :=
  2*log ((k:ℝ)*w+1) + (k:ℝ)*w*log ((k:ℝ)+d) -
    (k:ℝ)*(w*r.A-(d:ℝ)*(1+log w))

lemma enough (r : Shape d) (hk : 0<k) (hw : 0<w)
    {f : Fin w → Fin d} (hf : ∀ j, (mult f j:ℝ)=w*r.p j)
    (hS : r.price k w ≤ (S:ℝ)*log 2) (σ : Ranking (k*w)) :
    log (Fintype.card (Ranking (k*w))) <
      ((2^S:ℕ):ℝ)*((compatible σ f).card / Fintype.card (Labels k w d) : ℝ) := by
  have hc : (0:ℝ)<(orbit f).card := by exact_mod_cast (orbit_ne f).card_pos
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hd' : 0 < (k:ℝ)+d := by positivity
  have he : (w:ℝ)*r.A-(d:ℝ)*(1+log w) ≤ log (orbit f).card :=
    orbit_rate hw r.positive r.norm (fun j => (card_filter_le _ _).trans (by simp)) hf
  simp only [Ranking,Fintype.card_perm,Fintype.card_fin,card_compatible,
    Labels,Fintype.card_fun,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  refine (slack_factorial (Nat.mul_pos hk hw)).trans_le ?_
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_mul]
  unfold price at hS
  linarith [mul_le_mul_of_nonneg_left he hk'.le]

/-- Simultaneous finite zero-error achievability with explicit overhead. -/
theorem achievable (r : Shape d) (hk : 0<k) (hw : 0<w)
    (hd : r.denom ∣ w) (hS : r.price k w ≤ (S:ℝ)*log 2) :
    Feasible (k*w) S ⌈(w:ℝ)*r.C⌉₊ := by
  classical
  obtain ⟨f,hf⟩ := r.realized hd
  letI : Nonempty (Labels k w d) := ⟨fun _ => ⟨0,by omega⟩⟩
  obtain ⟨table,ht⟩ := cover (2^S) (fun σ : Ranking (k*w) => compatible σ f)
    (r.enough hk hw hf hS)
  refine ⟨fun σ => (ht σ).choose, fun i t _ => ?_⟩
  rw [pre_rank]
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (all_prefixes r hf _ (table i) ?_ t).trans ?_
  · intro σ hσ
    rw [← (mem_filter.mp hσ).2]
    exact (ht σ).choose_spec
  · rw [Nat.cast_pow,Nat.cast_ofNat,← exp_log (show (0:ℝ)<2 by norm_num),← exp_nat_mul]
    simp only [log_exp]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil _) ltwo.le)

end Shape
end E84
