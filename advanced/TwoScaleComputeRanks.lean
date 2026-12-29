import TwoScaleComputeCycles

/-! Compute the second rank from integral boundary and reward columns.
No solver for the normalizing potentials is required. -/
namespace SSM.TwoScale.Compute
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def stack (B : I → J → ℚ) (Y : I → L → ℚ) : Matrix I (J ⊕ L) ℚ :=
  Matrix.of fun i => Sum.elim (B i) (Y i)

omit [Fintype J] [Fintype L] in
theorem stack_ker (B : I → J → ℚ) (Y : I → L → ℚ) :
    LinearMap.ker (Fintype.linearCombination ℚ (stack B Y).row) =
      LinearMap.ker (Fintype.linearCombination ℚ B) ⊓
        LinearMap.ker (Fintype.linearCombination ℚ Y) := by
  ext c
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.mem_ker]
  simp only [funext_iff,Fintype.linearCombination_apply,Finset.sum_apply,
    Pi.smul_apply,Pi.zero_apply,stack,Matrix.row_apply,Matrix.of_apply,Sum.forall,
    Sum.elim_inl,Sum.elim_inr]

theorem matrix_rank (B : I → J → ℚ) :
    (Matrix.of B).rank = Module.finrank ℚ (LinearMap.range (Fintype.linearCombination ℚ B)) := by
  rw [Matrix.rank_eq_finrank_span_row,Fintype.range_linearCombination]
  rfl

theorem rank_add (B : I → J → ℚ) (Y : I → L → ℚ) :
    (stack B Y).rank = (Matrix.of B).rank + Module.finrank ℚ
      ((LinearMap.ker (Fintype.linearCombination ℚ B)).map (Fintype.linearCombination ℚ Y)) := by
  let b := Fintype.linearCombination ℚ B
  let y := Fintype.linearCombination ℚ Y
  let p := LinearMap.ker b
  have stacked := (Fintype.linearCombination ℚ (stack B Y).row).finrank_range_add_finrank_ker
  rw [stack_ker,← matrix_rank] at stacked
  have ker : Module.finrank ℚ (LinearMap.ker (y.domRestrict p)) =
      Module.finrank ℚ ↥(p ⊓ LinearMap.ker y) := by
    rw [LinearMap.ker_domRestrict]
    have e := (Submodule.equivMapOfInjective p.subtype p.injective_subtype
      ((LinearMap.ker y).comap p.subtype)).finrank_eq
    rwa [Submodule.map_comap_eq,Submodule.range_subtype] at e
  have rest := (y.domRestrict p).finrank_range_add_finrank_ker
  rw [ker,LinearMap.range_domRestrict] at rest
  apply Nat.add_right_cancel (m:=Module.finrank ℚ ↥(p ⊓ LinearMap.ker y))
  rw [matrix_rank B]
  change _ = Module.finrank ℚ (LinearMap.range b) + Module.finrank ℚ (p.map y) + _
  rw [add_assoc,rest]
  exact stacked.trans b.finrank_range_add_finrank_ker.symm

variable (M : System Q A (Fin d))

def B (j : ℕ) : Matrix (Edge M.step j) Q ℚ := Matrix.of (boundary M.step j)

def BY (j : ℕ) := stack (boundary M.step j) (diff M.step j (pay M))

variable [Fintype Q] [Fintype A]

theorem certificate_size (j : ℕ) :
    Fintype.card (Edge M.step j) ≤ Fintype.card Q ^ 2 * Fintype.card A := by
  unfold Edge Pair
  rw [Fintype.card_prod,sq,← Fintype.card_prod (α:=Q) (β:=Q)]
  exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le (fun x : Q × Q => Past.Block M.step j x.1 x.2))

theorem rank_difference (z : Q → Vec d) (norm : Normal M.step (pay M) z) (j : ℕ) :
    Module.finrank ℚ (V M z j) = (BY M j).rank - (B M j).rank := by
  rw [V,certificate_space M.step (connected M) j (pay M) z norm,BY,rank_add,B,
    Nat.add_sub_cancel_left]

/-- Both the partition index and all matrices in the right hand side
are independent of the chosen normalizing solution. -/
theorem r_formula (z : Q → Vec d) (norm : Normal M.step (pay M) z) (K : ℕ) :
    let j := min (K-1) (Fintype.card Q-1)
    r M z K = (BY M j).rank - (B M j).rank := by
  dsimp only
  rw [← rank_difference M z norm,r]
  rcases le_total K (Fintype.card Q) with h|h
  · rw [min_eq_left (Nat.sub_le_sub_right h 1)]
  rw [min_eq_right (Nat.sub_le_sub_right h 1),V_cutoff M z K h]

theorem formulas (R : Routes (graph M)) (K : ℕ) :
    let j := min (K-1) (Fintype.card Q-1)
    h M = (fastMatrix M R).rank ∧
    (∃ z, z M.o = 0 ∧ Normal M.step (pay M) z) ∧
    ∀ z, Normal M.step (pay M) z → r M z K = (BY M j).rank - (B M j).rank :=
  ⟨h_formula M R,normalize _ (connected M) M.o (pay M),fun z hz => r_formula M z hz K⟩

end
end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.formulas
#print axioms SSM.TwoScale.Compute.certificate_size
