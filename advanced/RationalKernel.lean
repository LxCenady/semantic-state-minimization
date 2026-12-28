import FixedKernel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Theorem 12's fixed-summary necessity for one row restricted to its
specified domain: rational kernel witness -> integer count-vector family ->
finite-control collision -> linear row-span inclusion. This is the local
algebraic necessity, not the full table-minimum or asymptotic exponents. -/
namespace SSM.RationalKernel
open scoped BigOperators
open SSM.FixedKernel

variable (n : Nat)
def asRat (x : Fin n → ℤ) : Fin n → ℚ := fun i => x i

theorem clear_denominators (u : Fin n → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ v : Fin n → ℤ, asRat n v = (d:ℚ) • u := by
  classical
  let d : ℕ := ∏ i : Fin n, (u i).den
  have dn : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (u i).den_nz)
  let v (i : Fin n) : ℤ := ((d/(u i).den : ℕ):ℤ) * (u i).num
  refine ⟨d,dn,v,?_⟩
  funext i
  have dv : (u i).den ∣ d := Finset.dvd_prod_of_mem (fun j : Fin n => (u j).den) (Finset.mem_univ i)
  have dmNat := Nat.div_mul_cancel dv
  have dm : ((d/(u i).den : ℕ):ℚ) * ((u i).den:ℚ) = (d:ℚ) := by exact_mod_cast dmNat
  have den : ((u i).den:ℚ) ≠ 0 := by exact_mod_cast (u i).den_nz
  simp only [asRat,v,Int.cast_mul,Int.cast_natCast,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ((d:ℚ) * (u i).num) / (u i).den := by
      apply (eq_div_iff den).2
      calc
        _ = ((d/(u i).den : ℕ):ℚ) * ((u i).den:ℚ) * (u i).num := by ring
        _ = _ := by rw [dm]
    _ = _ := by rw [mul_div_assoc, Rat.num_div_den]

theorem line_cast (x v : Fin n → ℤ) (t : Nat) :
    asRat n (line x v t) = asRat n x + (t:ℚ) • asRat n v := by
  funext i
  simp [asRat,line]

variable {S : Type}

/-- Correct readout on every nonnegative integral count vector requires that
all rational common kernel directions of the fixed forms annihilate the row,
regardless of the history-dependent finite control. -/
theorem kernel_inclusion (k : Nat) (L : Fin k → (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (K : (Fin n → ℚ) →ₗ[ℚ] ℚ) (all : List S) (full : ∀ s, s ∈ all)
    (control : (Fin n → ℤ) → S) (read : (Fin k → ℚ) → S → ℚ)
    (correct : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i) → read (fun j => L j (asRat n x)) (control x) = K (asRat n x)) :
    (⨅ j, LinearMap.ker (L j)) ≤ LinearMap.ker K := by
  classical
  intro u member
  have hu : ∀ j, L j u = 0 := fun j => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp member j)
  apply LinearMap.mem_ker.mpr
  by_contra neq
  obtain ⟨d,nonzero,v,clear⟩ := clear_denominators n u
  have hz : ∀ j, L j (asRat n v) = 0 := by
    intro j
    rw [clear,map_smul,hu j,smul_zero]
  have slope : K (asRat n v) ≠ 0 := by
    rw [clear,map_smul,smul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast nonzero) neq
  obtain ⟨x,legal⟩ := positive_segment (fun _ : Fin n => True) v (fun i h => False.elim (h trivial)) all.length
  let xs := (List.range (all.length+1)).map (fun t => control (line x v t))
  have q (t : Nat) : (fun j => L j (asRat n (line x v t))) = fun j => L j (asRat n x) := by
    funext j
    rw [line_cast,map_add,map_smul,hz j,smul_zero,add_zero]
  have inject : ∀ t s, t ≤ all.length → s ≤ all.length → control (line x v t) = control (line x v s) → t = s := by
    intro t s ht hs eq
    have a := correct (line x v t) (fun i => (legal t ht i).1)
    have b := correct (line x v s) (fun i => (legal s hs i).1)
    rw [q,eq,line_cast,map_add,map_smul,smul_eq_mul] at a
    rw [q,line_cast,map_add,map_smul,smul_eq_mul] at b
    have h : (t:ℚ)*K (asRat n v) = (s:ℚ)*K (asRat n v) := by linarith
    have hts : (t:ℚ) = (s:ℚ) := mul_right_cancel₀ slope h
    exact_mod_cast hts
  have nd : xs.Pairwise Ne := by
    unfold xs
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem (R := fun t s : Nat => t < s) _ List.pairwise_lt_range
    intro t s ht hs order eq
    simp only [List.mem_range] at ht hs
    have same := inject t s (by omega) (by omega) eq
    omega
  have absurd := Past.length_le xs all nd (fun s _ => full s)
  simp [xs] at absurd

/-- The required row must be in the span of the fixed counter forms on its
specified columns. This uses actual mathlib linear maps over ℚ. -/
theorem necessary_row_span (k : Nat) (L : Fin k → (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (K : (Fin n → ℚ) →ₗ[ℚ] ℚ) (all : List S) (full : ∀ s, s ∈ all)
    (control : (Fin n → ℤ) → S) (read : (Fin k → ℚ) → S → ℚ)
    (correct : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i) → read (fun j => L j (asRat n x)) (control x) = K (asRat n x)) :
    K ∈ Submodule.span ℚ (Set.range L) :=
  mem_span_of_iInf_ker_le_ker (kernel_inclusion n k L K all full control read correct)

end SSM.RationalKernel
#print axioms SSM.RationalKernel.clear_denominators
#print axioms SSM.RationalKernel.necessary_row_span
