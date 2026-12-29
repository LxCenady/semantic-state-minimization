import GatedModel

/-! Transport of the intervals [z h, z h + Δ] and exact integral rounding
for selected and unselected addresses under common decay. -/
namespace SSM.Gated.Params
noncomputable section
variable (p : Params)

def Box (n : ℕ) (x : ℝ) := n*p.h ≤ x ∧ x ≤ n*p.h+p.Δ ∧ x ≤ 1

def midpoint (n : ℕ) := min 1 (n*p.h+p.ε)

theorem read_error {n : ℕ} {x : ℝ} (hx : p.Box n x) : |p.midpoint n - x| ≤ p.ε := by
  obtain ⟨l,u,cap⟩ := hx
  unfold Δ at u
  unfold midpoint
  rw [abs_le]
  constructor
  · apply le_sub_iff_add_le.mpr
    exact le_min (by linarith [p.tolerance]) (by linarith)
  · linarith [min_le_right (1:ℝ) (n*p.h+p.ε)]

theorem decay {n : ℕ} {x : ℝ} (hx : p.Box n x) : p.Box (n/p.b) (p.α*x) := by
  obtain ⟨l,u,cap⟩ := hx
  have div : (p.b:ℝ)*(↑(n/p.b):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n p.b
  have rem : (n:ℝ) + 1 ≤ p.b*(↑(n/p.b):ℝ) + p.b := by
    have np : 0 < p.b := by have := p.base; omega
    have eq := Nat.div_add_mod n p.b
    have lt := Nat.mod_lt n np
    exact_mod_cast (show n+1 ≤ p.b*(n/p.b)+p.b by omega)
  have sub := mul_le_mul_of_nonneg_right div p.h_pos.le
  have top := mul_le_mul_of_nonneg_right rem p.h_pos.le
  have slack := mul_le_mul_of_nonneg_left p.h_le (show (0:ℝ) ≤ p.b-1 by linarith [p.base_ge])
  unfold Box α
  rw [one_div,inv_mul_eq_div]
  refine ⟨(le_div_iff₀ p.base_pos).mpr ?_,(div_le_iff₀ p.base_pos).mpr ?_,
    (div_le_iff₀ p.base_pos).mpr ?_⟩
  · linarith
  · linarith
  · linarith [p.base_ge]

def start (n : ℕ) (v : ℝ) := p.β*v+p.γ*(n*p.h)

def roundDigit (s : ℝ) := ⌈s/p.h⌉₊ - 1

theorem round_bounds {s : ℝ} (hs : 0 ≤ s) :
    (p.roundDigit s:ℝ)*p.h ≤ s ∧ s ≤ (p.roundDigit s:ℝ)*p.h+p.h := by
  have h := Nat.le_ceil (s/p.h)
  have e : ⌈s/p.h⌉₊ ≤ p.roundDigit s + 1 := by unfold roundDigit; omega
  have e' : (⌈s/p.h⌉₊:ℝ) ≤ p.roundDigit s + (1:ℝ) := by exact_mod_cast e
  constructor
  · by_cases zero : p.roundDigit s = 0
    · simpa [zero] using hs
    have le : p.roundDigit s < ⌈s/p.h⌉₊ := by unfold roundDigit at *; omega
    exact ((lt_div_iff₀ p.h_pos).mp (Nat.lt_ceil.mp le)).le
  · linarith [(div_le_iff₀ p.h_pos).mp (h.trans e')]

theorem strength_bound : p.β ≤ (1-p.γ)^2 := by
  nlinarith [p.gamma_bounds.2,sq_nonneg p.γ]

theorem start_bound {n : ℕ} (hn : n ≤ p.m) {v : ℝ} (hv : v ≤ 1) :
    p.start n v ≤ ((p.m:ℝ)+1)*p.h := by
  have hs : 1-p.γ ≤ ((p.m:ℝ)+1)*p.h := by
    unfold h
    linarith [mul_le_mul_of_nonneg_right p.m_spec.2 p.complement.le]
  have hb : p.β ≤ ((p.m:ℝ)+1)*p.h*(1-p.γ) := by
    linarith [p.strength_bound,mul_le_mul_of_nonneg_right hs p.complement.le]
  have hn' : (n:ℝ) ≤ (p.m:ℝ)+1 := by
    exact_mod_cast Nat.le_succ_of_le hn
  have lo := mul_le_mul_of_nonneg_right hn' p.h_pos.le
  unfold start
  linarith [mul_le_mul_of_nonneg_left lo p.gamma_bounds.1,
    mul_le_mul_of_nonneg_left hv p.strength.le]

theorem digit_bound {n : ℕ} (hn : n ≤ p.m) {v : ℝ} (hv : v ≤ 1) :
    p.roundDigit (p.start n v) ≤ p.m := by
  have h : ⌈p.start n v / p.h⌉₊ ≤ p.m+1 := by
    rw [Nat.ceil_le,Nat.cast_add,Nat.cast_one]
    exact (div_le_iff₀ p.h_pos).mpr (p.start_bound hn hv)
  unfold roundDigit
  omega

theorem selected {n : ℕ} {x v : ℝ} (hx : p.Box n x) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    p.Box (p.roundDigit (p.start n v)) (p.γ*x+p.β*v) := by
  obtain ⟨l,u,cap⟩ := hx
  have non : 0 ≤ p.start n v := add_nonneg (mul_nonneg p.strength.le hv.1)
    (mul_nonneg p.gamma_bounds.1 (mul_nonneg (Nat.cast_nonneg _) p.h_pos.le))
  obtain ⟨a,b⟩ := p.round_bounds non
  have e : p.h + p.γ*p.Δ = p.Δ := by unfold h; ring
  have s : p.start n v = p.β*v+p.γ*(n*p.h) := rfl
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left l p.gamma_bounds.1]
  · linarith [mul_le_mul_of_nonneg_left u p.gamma_bounds.1]
  · linarith [mul_le_mul_of_nonneg_left cap p.gamma_bounds.1,
      mul_le_mul_of_nonneg_left hv.2 p.strength.le,p.gamma_bounds.2,p.cap]

end
end SSM.Gated.Params
#print axioms SSM.Gated.Params.decay
#print axioms SSM.Gated.Params.digit_bound
#print axioms SSM.Gated.Params.selected
