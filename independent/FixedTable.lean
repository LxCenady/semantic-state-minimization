import Std

namespace FixedTable

-- A fraction represented by integer numerator and nonzero integer denominator.
-- Reduction to lowest terms is unnecessary: equality with the specified
-- integer entries is modeled by cross multiplication.
structure Fraction where
  num : Int
  den : Int
  nonzero : den ≠ 0

def entry (i j : Fin 3) : Option Int :=
  if i = 0 then
    if j = 2 then none else some 1
  else if i = 1 then
    if j = 0 then none else some 1
  else if j = 1 then none else if j = 0 then some 1 else some 2

def oneFits (u v : Fin 3 → Fraction) : Prop :=
  ∀ i j a, entry i j = some a →
    (u i).num * (v j).num = a * ((u i).den * (v j).den)

-- A 1×1 specified rectangle exists, and no rectangle of size two by two
-- is fully specified. Hence Example 13's largest fully specified rank is 1.
theorem specified_one : entry 0 0 = some 1 := by decide

theorem no_rectangle :
    ∀ i k j l : Fin 3, i ≠ k → j ≠ l →
      ¬ ((entry i j).isSome ∧ (entry i l).isSome ∧
        (entry k j).isSome ∧ (entry k l).isSome) := by decide

theorem no_one_factor (u v : Fin 3 → Fraction) : ¬ oneFits u v := by
  intro h
  have h00 := h 0 0 1 (by decide)
  have h01 := h 0 1 1 (by decide)
  have h11 := h 1 1 1 (by decide)
  have h12 := h 1 2 1 (by decide)
  have h20 := h 2 0 1 (by decide)
  have h22 := h 2 2 2 (by decide)
  simp only [Int.one_mul] at h00 h01 h11 h12 h20
  have a : ((u 0).num * (v 0).num * ((u 1).num * (v 1).num)) *
      ((u 2).num * (v 2).num) =
      ((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
      (2 * ((u 2).den * (v 2).den)) := by rw [h00, h11, h22]
  have b : ((u 0).num * (v 1).num * ((u 1).num * (v 2).num)) *
      ((u 2).num * (v 0).num) =
      ((u 0).den * (v 1).den * ((u 1).den * (v 2).den)) *
      ((u 2).den * (v 0).den) := by rw [h01, h12, h20]
  have eq : ((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
      (2 * ((u 2).den * (v 2).den)) =
      ((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
      ((u 2).den * (v 2).den) := by
    calc
      _ = _ := a.symm
      _ = ((u 0).num * (v 1).num * ((u 1).num * (v 2).num)) *
        ((u 2).num * (v 0).num) := by ac_rfl
      _ = _ := b
      _ = _ := by ac_rfl
  have ne : ((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
      ((u 2).den * (v 2).den) ≠ 0 := by
    exact Int.mul_ne_zero
      (Int.mul_ne_zero (Int.mul_ne_zero (u 0).nonzero (v 0).nonzero)
        (Int.mul_ne_zero (u 1).nonzero (v 1).nonzero))
      (Int.mul_ne_zero (u 2).nonzero (v 2).nonzero)
  have eq' : 2 * (((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
      ((u 2).den * (v 2).den)) =
      ((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
      ((u 2).den * (v 2).den) := by
    calc
      _ = ((u 0).den * (v 0).den * ((u 1).den * (v 1).den)) *
        (2 * ((u 2).den * (v 2).den)) := by ac_rfl
      _ = _ := eq
  omega

-- Explicit rank-at-most-two completion from the manuscript. Integer factors
-- give rational factors with denominator 1.
def u (i : Fin 3) : Int := if i = 2 then 1 else 0
def v (j : Fin 3) : Int := if j = 2 then 1 else 0

def completed (i j : Fin 3) : Int := 1 + u i * v j

theorem completion_fits :
  ∀ i j : Fin 3, ∀ a ∈ entry i j, completed i j = a := by
  intro i j a ha
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [entry, completed, u, v] at ha ⊢ <;> omega

theorem completion_two_factors :
  ∀ i j : Fin 3, completed i j = (1 : Int) * 1 + u i * v j := by
  intro i j
  simp [completed]

#print axioms specified_one
#print axioms no_rectangle
#print axioms no_one_factor
#print axioms completion_fits
#print axioms completion_two_factors

end FixedTable
