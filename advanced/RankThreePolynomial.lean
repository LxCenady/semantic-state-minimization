import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.BigOperators.Fin

/-! Manuscript Proposition 14, explicit reverse reduction core.
A finite rational partial table is a list of specified entries, each
given by an integer numerator and nonzero integer denominator. Construct
one integer-coefficient multivariate polynomial whose rational zeros
are exactly its three-coordinate bilinear factorizations. The separate
matrix-rank/factorization theorem, forward Shitov construction and
computability/undecidability chain are not assumed or claimed here. -/
namespace SSM.RankThreePolynomial
noncomputable section
open MvPolynomial
open scoped BigOperators

variable (m n : Nat)
abbrev Var := (Fin m × Fin 3) ⊕ (Fin n × Fin 3)
structure Entry where
  row : Fin m
  col : Fin n
  num : ℤ
  den : ℤ
  nonzero : den ≠ 0

abbrev Poly := MvPolynomial (Var m n) ℤ

def bilinear (r : Fin m) (c : Fin n) : Poly m n :=
  X (.inl (r,0)) * X (.inr (c,0)) +
  X (.inl (r,1)) * X (.inr (c,1)) +
  X (.inl (r,2)) * X (.inr (c,2))

def residual (e : Entry m n) : Poly m n := C e.den * bilinear m n e.row e.col - C e.num

def feasibility : List (Entry m n) → Poly m n
  | [] => 0
  | e::es => (residual m n e)^2 + feasibility es

def evalQ (v : Var m n → ℚ) : Poly m n →+* ℚ := eval₂Hom (Int.castRingHom ℚ) v

def dot3 (u : Fin m → Fin 3 → ℚ) (v : Fin n → Fin 3 → ℚ) (r : Fin m) (c : Fin n) : ℚ :=
  u r 0 * v c 0 + u r 1 * v c 1 + u r 2 * v c 2

def fits (es : List (Entry m n)) (u : Fin m → Fin 3 → ℚ) (v : Fin n → Fin 3 → ℚ) : Prop :=
  ∀ e ∈ es, dot3 m n u v e.row e.col = (e.num:ℚ)/(e.den:ℚ)

def assignment (u : Fin m → Fin 3 → ℚ) (v : Fin n → Fin 3 → ℚ) : Var m n → ℚ :=
  Sum.elim (fun p => u p.1 p.2) (fun p => v p.1 p.2)

theorem eval_residual (a : Var m n → ℚ) (e : Entry m n) :
    evalQ m n a (residual m n e) =
      (e.den:ℚ) * (a (.inl (e.row,0)) * a (.inr (e.col,0)) +
       a (.inl (e.row,1)) * a (.inr (e.col,1)) + a (.inl (e.row,2)) * a (.inr (e.col,2))) - (e.num:ℚ) := by
  simp only [evalQ,residual,bilinear,map_sub,map_mul,map_add,eval₂Hom_C,eval₂Hom_X']
  rfl

theorem eval_feasibility_nonneg (a : Var m n → ℚ) (es : List (Entry m n)) :
    0 ≤ evalQ m n a (feasibility m n es) := by
  induction es with
  | nil => simp [feasibility]
  | cons e es ih =>
    simp only [feasibility,map_add,map_pow]
    exact add_nonneg (sq_nonneg _) ih

theorem zero_iff_residuals (a : Var m n → ℚ) (es : List (Entry m n)) :
    evalQ m n a (feasibility m n es) = 0 ↔ ∀ e ∈ es, evalQ m n a (residual m n e) = 0 := by
  induction es with
  | nil => simp [feasibility]
  | cons e es ih =>
    simp only [feasibility,map_add,map_pow,List.forall_mem_cons]
    constructor
    · intro h
      have h₁ := sq_nonneg (evalQ m n a (residual m n e))
      have h₂ := eval_feasibility_nonneg m n a es
      have z₁ : evalQ m n a (residual m n e) = 0 := by nlinarith
      have z₂ : evalQ m n a (feasibility m n es) = 0 := by nlinarith
      exact ⟨z₁,ih.mp z₂⟩
    · rintro ⟨h₁,h₂⟩
      rw [h₁,ih.mpr h₂]
      norm_num

theorem residual_iff_entry (a : Var m n → ℚ) (e : Entry m n) :
    evalQ m n a (residual m n e) = 0 ↔
      dot3 m n (fun r k => a (.inl (r,k))) (fun c k => a (.inr (c,k))) e.row e.col = (e.num:ℚ)/(e.den:ℚ) := by
  have nz : (e.den:ℚ) ≠ 0 := by exact_mod_cast e.nonzero
  rw [eval_residual,sub_eq_zero,eq_div_iff nz]
  unfold dot3
  rw [mul_comm (e.den:ℚ)]

/-- One explicit integer polynomial (constructed from the specified entries)
has a rational root iff a compatible three-coordinate factorization exists. -/
theorem factorization_iff_rational_root (es : List (Entry m n)) :
    (∃ u v, fits m n es u v) ↔ ∃ a : Var m n → ℚ, evalQ m n a (feasibility m n es) = 0 := by
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨assignment m n u v,(zero_iff_residuals m n _ es).mpr ?_⟩
    intro e he
    apply (residual_iff_entry m n _ e).mpr
    exact h e he
  · rintro ⟨a,h⟩
    refine ⟨(fun r k => a (.inl (r,k))), (fun c k => a (.inr (c,k))), ?_⟩
    intro e he
    exact (residual_iff_entry m n a e).mp ((zero_iff_residuals m n a es).mp h e he)


/-- Zero padding an r-dimensional expansion to exactly 3 coordinates. -/
theorem sum_pad (r : Nat) (le : r ≤ 3) (f : Fin r → ℚ) :
    (∑ k : Fin 3, if h : k.val < r then f ⟨k.val,h⟩ else 0) = ∑ k : Fin r, f k := by
  let g : Nat → ℚ := fun k => if h : k < r then f ⟨k,h⟩ else 0
  calc
    _ = ∑ k : Fin 3, g k.val := rfl
    _ = ∑ k ∈ Finset.range 3, g k := Fin.sum_univ_eq_sum_range g 3
    _ = ∑ k ∈ Finset.range r, g k := by
      symm
      apply Finset.sum_subset (Finset.range_mono le)
      intro k _ out
      simp only [Finset.mem_range] at out
      simp [g,out]
    _ = ∑ k : Fin r, g k.val := (Fin.sum_univ_eq_sum_range g r).symm
    _ = ∑ k : Fin r, f k := by
      apply Finset.sum_congr rfl
      intro k _
      simp [g,k.isLt]

/-- Matrix-rank <= 3 gives a three-dimensional bilinear factorization,
by taking a basis of the column span and padding with zero coordinates. -/
theorem factors_of_rank (M : Matrix (Fin m) (Fin n) ℚ) (rank : M.rank ≤ 3) :
    ∃ u : Fin m → Fin 3 → ℚ, ∃ v : Fin n → Fin 3 → ℚ,
      ∀ i j, M i j = dot3 m n u v i j := by
  let S := Submodule.span ℚ (Set.range M.col)
  let r := Module.finrank ℚ S
  have le : r ≤ 3 := by rw [Matrix.rank_eq_finrank_span_cols] at rank; exact rank
  let b : Basis (Fin r) ℚ S := Module.finBasis ℚ S
  let c (j : Fin n) : S := ⟨M.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let u (i : Fin m) (k : Fin 3) : ℚ := if h : k.val < r then (b ⟨k.val,h⟩).val i else 0
  let v (j : Fin n) (k : Fin 3) : ℚ := if h : k.val < r then b.repr (c j) ⟨k.val,h⟩ else 0
  refine ⟨u,v,?_⟩
  intro i j
  have expand := congrArg (fun z : S => z.val i) (b.sum_repr (c j))
  change ((↑(∑ k : Fin r, (b.repr (c j)) k • b k) : Fin m → ℚ) i) = M i j at expand
  rw [Submodule.coe_sum] at expand
  simp only [Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at expand
  have e : (∑ k : Fin r, (b k).val i * b.repr (c j) k) = M i j := by simpa only [mul_comm] using expand
  have eq : (∑ k : Fin 3, u i k * v j k) = ∑ k : Fin r, (b k).val i * b.repr (c j) k := by
    rw [← sum_pad r le (fun k => (b k).val i * b.repr (c j) k)]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.val < r <;> simp [u,v,h]
  unfold dot3
  rw [← Fin.sum_univ_three (fun k => u i k * v j k),eq,e]

/-- Conversely an explicit 3-coordinate factorization gives rank <= 3. -/
theorem rank_of_factors (u : Fin m → Fin 3 → ℚ) (v : Fin n → Fin 3 → ℚ) :
    Matrix.rank (fun i j => dot3 m n u v i j : Matrix (Fin m) (Fin n) ℚ) ≤ 3 := by
  let U : Matrix (Fin m) (Fin 3) ℚ := u
  let V : Matrix (Fin 3) (Fin n) ℚ := fun k j => v j k
  have eq : U * V = (fun i j => dot3 m n u v i j : Matrix (Fin m) (Fin n) ℚ) := by
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_three,U,V,dot3]
  rw [← eq]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

/-- Zero padding an r-dimensional expansion to a larger coordinate space. -/
theorem sum_pad_general (r k : Nat) (le : r ≤ k) (f : Fin r → ℚ) :
    (∑ k : Fin k, if h : k.val < r then f ⟨k.val,h⟩ else 0) = ∑ k : Fin r, f k := by
  let g : Nat → ℚ := fun k => if h : k < r then f ⟨k,h⟩ else 0
  calc
    _ = ∑ k : Fin k, g k.val := rfl
    _ = ∑ k ∈ Finset.range k, g k := Fin.sum_univ_eq_sum_range g k
    _ = ∑ k ∈ Finset.range r, g k := by
      symm
      apply Finset.sum_subset (Finset.range_mono le)
      intro k _ out
      simp only [Finset.mem_range] at out
      simp [g,out]
    _ = ∑ k : Fin r, g k.val := (Fin.sum_univ_eq_sum_range g r).symm
    _ = ∑ k : Fin r, f k := by
      apply Finset.sum_congr rfl
      intro k _
      simp [g,k.isLt]

/-- Matrix-rank <= k gives a k-dimensional bilinear factorization,
by taking a basis of the column span and padding with zero coordinates. -/
theorem matrix_factors_of_rank (k : Nat) (M : Matrix (Fin m) (Fin n) ℚ) (rank : M.rank ≤ k) :
    ∃ u : Fin m → Fin k → ℚ, ∃ v : Fin n → Fin k → ℚ,
      ∀ i j, M i j = (∑ a : Fin k, u i a * v j a) := by
  let S := Submodule.span ℚ (Set.range M.col)
  let r := Module.finrank ℚ S
  have le : r ≤ k := by rw [Matrix.rank_eq_finrank_span_cols] at rank; exact rank
  let b : Basis (Fin r) ℚ S := Module.finBasis ℚ S
  let c (j : Fin n) : S := ⟨M.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let u (i : Fin m) (k : Fin k) : ℚ := if h : k.val < r then (b ⟨k.val,h⟩).val i else 0
  let v (j : Fin n) (k : Fin k) : ℚ := if h : k.val < r then b.repr (c j) ⟨k.val,h⟩ else 0
  refine ⟨u,v,?_⟩
  intro i j
  have expand := congrArg (fun z : S => z.val i) (b.sum_repr (c j))
  change ((↑(∑ k : Fin r, (b.repr (c j)) k • b k) : Fin m → ℚ) i) = M i j at expand
  rw [Submodule.coe_sum] at expand
  simp only [Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] at expand
  have e : (∑ k : Fin r, (b k).val i * b.repr (c j) k) = M i j := by simpa only [mul_comm] using expand
  have eq : (∑ k : Fin k, u i k * v j k) = ∑ k : Fin r, (b k).val i * b.repr (c j) k := by
    rw [← sum_pad_general r k le (fun k => (b k).val i * b.repr (c j) k)]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.val < r <;> simp [u,v,h]
  rw [eq,e]

/-- Conversely an explicit k-coordinate factorization gives rank <= k. -/
theorem matrix_rank_of_factors (k : Nat) (u : Fin m → Fin k → ℚ) (v : Fin n → Fin k → ℚ) :
    Matrix.rank (fun i j => (∑ a : Fin k, u i a * v j a) : Matrix (Fin m) (Fin n) ℚ) ≤ k := by
  let U : Matrix (Fin m) (Fin k) ℚ := u
  let V : Matrix (Fin k) (Fin n) ℚ := fun k j => v j k
  have eq : U * V = (fun i j => (∑ a : Fin k, u i a * v j a) : Matrix (Fin m) (Fin n) ℚ) := by
    ext i j
    simp [Matrix.mul_apply,U,V]
  rw [← eq]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

def RankThreeCompletion (es : List (Entry m n)) : Prop :=
  ∃ M : Matrix (Fin m) (Fin n) ℚ, M.rank ≤ 3 ∧ ∀ e ∈ es, M e.row e.col = (e.num:ℚ)/(e.den:ℚ)

/-- Exact rank-<=3 completion equivalence for this finite integer-polynomial
construction.  This proves the semantic reverse reduction, not its computability
encoding or the forward Shitov reduction. -/
theorem completion_iff_rational_root (es : List (Entry m n)) :
    RankThreeCompletion m n es ↔ ∃ a : Var m n → ℚ, evalQ m n a (feasibility m n es) = 0 := by
  rw [← factorization_iff_rational_root]
  constructor
  · rintro ⟨M,rank,valid⟩
    obtain ⟨u,v,eq⟩ := factors_of_rank m n M rank
    refine ⟨u,v,?_⟩
    intro e he
    rw [← eq]
    exact valid e he
  · rintro ⟨u,v,h⟩
    exact ⟨(fun i j => dot3 m n u v i j), rank_of_factors m n u v, h⟩

end
end SSM.RankThreePolynomial
#print axioms SSM.RankThreePolynomial.factorization_iff_rational_root
#print axioms SSM.RankThreePolynomial.completion_iff_rational_root
