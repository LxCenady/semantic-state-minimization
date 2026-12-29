import TwoScaleComputeEntries

/-! Integer control during rational elimination. The elimination itself
uses one nonzero pivot at a time. Determinants here are proof witnesses
only, never a factorial-time prescription for the algorithm. -/
namespace SSM.TwoScale.Compute
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


variable {I J : Type}

def cost (W n : ℕ) := n.factorial * W^n

theorem det_bound {W : ℕ} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℚ) (h : ∀ i j, Small W (X i j)) :
    Small (cost W (Fintype.card I)) X.det := by
  rw [Matrix.det_apply',cost,← Fintype.card_perm,← Finset.card_univ]
  apply Small.sum
  intro σ
  have sign : Small 1 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) :=
    ⟨_,rfl,(Int.units_natAbs _).le⟩
  simpa only [one_mul,Finset.card_univ] using sign.mul
    (Small.prod Finset.univ (fun i => X (σ i) i) fun i => h _ _)

theorem cost_bits {W w : ℕ} (h : W ≤ 2^w) (n : ℕ) :
    cost W n ≤ 2^((n+w)*n) := by
  rw [cost,pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) (Nat.pow_le_pow_left h _)

def clear (X : Matrix I J ℚ) (p : I) (q : J) : Matrix I J ℚ :=
  Matrix.of fun i j => X i j - (X i q / X p q) * X p j

/-- Border any minor by the pivot. The row operation is multiplication
by a block triangular matrix with determinant one. -/
theorem border {T : Type} [Fintype T] [DecidableEq T]
    (X : Matrix I J ℚ) {p : I} {q : J} (hp : X p q ≠ 0) (u : T → I) (v : T → J) :
    X p q * ((clear X p q).submatrix u v).det =
      (X.submatrix (Sum.elim (fun _ : Fin 1 => p) u)
        (Sum.elim (fun _ : Fin 1 => q) v)).det := by
  let a : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => X p q
  let b : Matrix (Fin 1) T ℚ := Matrix.of fun _ j => X p (v j)
  let c : Matrix T (Fin 1) ℚ := Matrix.of fun i _ => X (u i) q
  let f : Matrix T (Fin 1) ℚ := Matrix.of fun i _ => -(X (u i) q / X p q)
  let L : Matrix (Fin 1 ⊕ T) (Fin 1 ⊕ T) ℚ := Matrix.fromBlocks 1 0 f 1
  have one : L.det = 1 := by simp [L,Matrix.det_fromBlocks_zero₁₂]
  have bot : f * a + c = 0 := by
    ext i j
    simp [a,c,f,Matrix.mul_apply,div_mul_cancel₀ _ hp]
  have right : f * b + X.submatrix u v = (clear X p q).submatrix u v := by
    ext i j
    simp [clear,b,f,Matrix.mul_apply,sub_eq_neg_add]
  have concat : X.submatrix (Sum.elim (fun _ : Fin 1 => p) u)
        (Sum.elim (fun _ : Fin 1 => q) v) = Matrix.fromBlocks a b c (X.submatrix u v) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [concat,← one_mul (Matrix.fromBlocks a b c (X.submatrix u v)).det,← one,← Matrix.det_mul]
  unfold L
  rw [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.one_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero,add_zero,bot,right,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_one]
  rfl

/-- D is the product of the k pivots used so far. Rows and columns in
the tested minors need not be distinct. -/
def Controlled (W k : ℕ) (D : ℚ) (X : Matrix I J ℚ) : Prop :=
  D ≠ 0 ∧ ∀ (T : Type) [Fintype T] [DecidableEq T] (u : T → I) (v : T → J),
    Small (cost W (k + Fintype.card T)) (D * (X.submatrix u v).det)

theorem controlled_start {W : ℕ} {X : Matrix I J ℚ} (h : ∀ i j, Small W (X i j)) :
    Controlled W 0 1 X := by
  refine ⟨one_ne_zero,?_⟩
  intro T _ _ u v
  rw [zero_add,one_mul]
  exact det_bound _ fun i j => h _ _

theorem controlled_step {W k : ℕ} {D : ℚ} {X : Matrix I J ℚ} {p : I} {q : J}
    (h : Controlled W k D X) (hp : X p q ≠ 0) :
    Controlled W (k+1) (D * X p q) (clear X p q) := by
  refine ⟨mul_ne_zero h.1 hp,?_⟩
  intro T _ _ u v
  rw [mul_assoc,border X hp]
  simpa only [Fintype.card_sum,Fintype.card_fin,add_assoc] using
    h.2 (Fin 1 ⊕ T) (Sum.elim (fun _ => p) u) (Sum.elim (fun _ => q) v)

theorem quotient_bound {W k : ℕ} {D : ℚ} {X : Matrix I J ℚ}
    (h : Controlled W k D X) (i : I) (j : J) :
    D ≠ 0 ∧ Small (cost W k) D ∧ Small (cost W (k+1)) (D * X i j) := by
  refine ⟨h.1,?_,?_⟩
  · simpa only [Fintype.card_fin,add_zero,Matrix.det_fin_zero,mul_one] using
      h.2 (Fin 0) (fun _ => i) (fun _ => j)
  · simpa only [Fintype.card_fin,Matrix.det_fin_one,Matrix.submatrix_apply] using
      h.2 (Fin 1) (fun _ => i) (fun _ => j)

end
end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.controlled_step
#print axioms SSM.TwoScale.Compute.quotient_bound
