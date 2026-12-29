import AsyncTargets

/-! The matching one-address quantizer. Choose a nearest grid point,
resolving ties once for all inputs. -/
namespace SSM.Async.Cell
noncomputable section
open scoped Classical
variable (p : Cell)

abbrev Grid := Fin (p.steps+1)

def first : p.Grid := ⟨0,Nat.succ_pos _⟩

def gap := (1-2*p.ε) / p.steps

theorem gap_spec : 0 < p.gap ∧ p.gap ≤ 2*p.η*p.ε ∧
    (p.steps : ℝ)*p.gap = 1-2*p.ε := by
  have pos : (0:ℝ) < p.steps := by exact_mod_cast p.steps_pos
  refine ⟨div_pos (by linarith [p.small]) pos, (div_le_iff₀ pos).mpr ?_,
    mul_div_cancel₀ _ pos.ne'⟩
  rw [mul_comm (2*p.η*p.ε)]
  exact (div_le_iff₀ p.denom).mp (Nat.le_ceil _)

def center (i : p.Grid) := p.ε + i.val*p.gap

theorem center_bounds (i : p.Grid) : p.ε ≤ p.center i ∧ p.center i ≤ 1-p.ε := by
  obtain ⟨h,_,e⟩ := p.gap_spec
  have hi : (i.val : ℝ) ≤ p.steps := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold center
  constructor <;> linarith [mul_le_mul_of_nonneg_right hi h.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) h.le]

theorem has_nearest (z : ℝ) :
    ∃ i : p.Grid, ∀ j : p.Grid, |p.center i - z| ≤ |p.center j - z| := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ
    (fun j => |p.center j - z|) ⟨p.first,Finset.mem_univ _⟩
  exact ⟨i,fun j => h j (Finset.mem_univ j)⟩

def nearest (z : ℝ) : p.Grid := (p.has_nearest z).choose

theorem nearest_error (z : ℝ) (lo : p.ε - p.η*p.ε ≤ z) (hi : z ≤ 1-p.ε + p.η*p.ε) :
    |p.center (p.nearest z) - z| ≤ p.η*p.ε := by
  let i := p.nearest z
  have best (j : p.Grid) : |p.center i - z| ≤ |p.center j - z| :=
    (p.has_nearest z).choose_spec j
  obtain ⟨h,cap,e⟩ := p.gap_spec
  change |p.center i - z| ≤ _
  rw [abs_le]
  constructor
  · by_contra! far
    have inside : i.val < p.steps := by
      by_contra! g
      have h' : (p.steps:ℝ) ≤ i.val := by exact_mod_cast g
      unfold center at far
      linarith [mul_le_mul_of_nonneg_right h' h.le]
    let j : p.Grid := ⟨i.val+1,Nat.succ_lt_succ inside⟩
    have eq : p.center j = p.center i + p.gap := by
      simp only [center,j,Nat.cast_add,Nat.cast_one]
      ring
    have h' := (neg_le_abs _).trans (best j)
    apply not_lt_of_ge h'
    rw [eq,abs_lt]
    constructor <;> linarith
  · by_contra! far
    have inside : 0 < i.val := by
      by_contra! g
      have eq : i.val = 0 := Nat.eq_zero_of_le_zero g
      simp only [center,eq,Nat.cast_zero,zero_mul,add_zero] at far
      linarith
    let j : p.Grid := ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have eq : p.center j = p.center i - p.gap := by
      simp only [center,j,Nat.cast_sub inside,Nat.cast_one]
      ring
    have h' := (le_abs_self _).trans (best j)
    apply not_lt_of_ge h'
    rw [eq,abs_lt]
    constructor <;> linarith

def update (v : ℝ) (i : p.Grid) := p.nearest (p.write v (p.center i))

theorem invariant {x v : ℝ} {i : p.Grid} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hx : |p.center i - x| ≤ p.ε) : |p.center (p.update v i) - p.write v x| ≤ p.ε := by
  obtain ⟨hlo,hhi⟩ := p.center_bounds i
  have slope := sub_nonneg.mpr p.contract
  have lo : p.ε-p.η*p.ε ≤ p.write v (p.center i) := by
    unfold write
    linarith [mul_le_mul_of_nonneg_left hlo slope, mul_nonneg p.rate.le hv.1]
  have hi : p.write v (p.center i) ≤ 1-p.ε+p.η*p.ε := by
    unfold write
    linarith [mul_le_mul_of_nonneg_left hhi slope,mul_le_mul_of_nonneg_left hv.2 p.rate.le]
  obtain ⟨a,b⟩ := abs_le.mp (p.nearest_error _ lo hi)
  obtain ⟨c,d⟩ := abs_le.mp hx
  unfold update
  rw [abs_le]
  have e : p.write v (p.center i) - p.write v x = (1-p.η)*(p.center i-x) := by
    unfold write
    ring
  constructor <;> linarith [mul_le_mul_of_nonneg_left c slope,mul_le_mul_of_nonneg_left d slope]

end
end SSM.Async.Cell

#print axioms SSM.Async.Cell.nearest_error
#print axioms SSM.Async.Cell.invariant
