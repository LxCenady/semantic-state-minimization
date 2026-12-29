import GatedShape
import AsyncHull

/-! One-key addressed writes under common decay. The physical recurrence
differs from Theorem 8. Only the machine interface and legal words are shared. -/
namespace SSM.Gated
noncomputable section
open scoped Classical
open SSM.Async

structure Params where
  b : ℕ
  β : ℝ
  ε : ℝ
  base : 2 ≤ b
  strength : 0 < β
  cap : β ≤ 1
  tolerance : 0 < ε

namespace Params
variable (p : Params) {d : ℕ} {S : Type}

def α := 1/(p.b:ℝ)
def γ := p.α*(1-p.β)
def Δ := 2*p.ε
def m := ⌈1/p.Δ⌉₊-1
def h := p.Δ*(1-p.γ)

abbrev Memory (d : ℕ) := States d p.b p.m

theorem base_ge : (2:ℝ) ≤ p.b := by exact_mod_cast p.base
theorem base_pos : (0:ℝ) < p.b := by linarith [p.base_ge]
theorem delta_pos : 0 < p.Δ := mul_pos two_pos p.tolerance

theorem alpha_bounds : 0 < p.α ∧ p.α ≤ 1/2 :=
  ⟨div_pos one_pos p.base_pos,by
    apply (div_le_iff₀ p.base_pos).mpr
    linarith [p.base_ge]⟩

theorem gamma_bounds : 0 ≤ p.γ ∧ p.γ ≤ (1-p.β)/2 := by
  have h := sub_nonneg.mpr p.cap
  exact ⟨mul_nonneg p.alpha_bounds.1.le h,by
    unfold γ
    linarith [mul_le_mul_of_nonneg_right p.alpha_bounds.2 h]⟩

theorem complement : 0 < 1-p.γ := by linarith [p.gamma_bounds.2,p.strength]

theorem h_pos : 0 < p.h := mul_pos p.delta_pos p.complement

theorem h_le : p.h ≤ p.Δ := by
  unfold h
  linarith [mul_nonneg p.delta_pos.le p.gamma_bounds.1]

theorem m_spec : (p.m:ℝ)*p.Δ < 1 ∧ 1 ≤ ((p.m:ℝ)+1)*p.Δ := by
  have pos := Nat.ceil_pos.mpr (div_pos one_pos p.delta_pos)
  have eq : p.m+1 = ⌈1/p.Δ⌉₊ := Nat.sub_add_cancel pos
  constructor
  · exact (lt_div_iff₀ p.delta_pos).mp (Nat.lt_ceil.mp (by omega))
  · have h := Nat.le_ceil (1/p.Δ)
    rw [← eq,Nat.cast_add,Nat.cast_one] at h
    exact (div_le_iff₀ p.delta_pos).mp h

/-- Digit grid including both endpoints when m is positive.
The singleton grid at m = 0 uses the sole level zero. -/
def levels := (Finset.range (p.m+1)).image fun k : ℕ => (k:ℝ)/p.m

theorem mem_levels {k : ℕ} (hk : k ≤ p.m) : (k:ℝ)/p.m ∈ p.levels :=
  Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩

theorem levels_card : p.levels.card = p.m+1 := by
  by_cases e : p.m = 0
  · simp [levels,e]
  · have pos : (p.m:ℝ) ≠ 0 := by exact_mod_cast e
    unfold levels
    rw [Finset.card_image_of_injective,Finset.card_range]
    intro i j eq
    exact_mod_cast (div_left_inj' pos).mp eq

theorem levels_inside : (p.levels : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro v hv
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases e : p.m = 0
  · simp [e]
  · have pos : (0:ℝ) < p.m := by exact_mod_cast Nat.pos_of_ne_zero e
    refine ⟨by positivity,(div_le_iff₀ pos).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast le

/-- All addresses start at zero. Lists record the newest address first. -/
def value : List (Fin d × ℝ) → Fin d → ℝ
  | [], _ => 0
  | (i,v)::w, j => if j = i then p.γ * value w j + p.β*v else p.α * value w j

def Correct (A : Set ℝ) (c : Code (Fin d) S) :=
  ∀ w, Legal (fun _ => A) w → ∀ j, |c.read (c.run w) j - p.value w j| ≤ p.ε

end Params
end
end SSM.Gated
#print axioms SSM.Gated.Params.levels_card
#print axioms SSM.Gated.Params.m_spec
