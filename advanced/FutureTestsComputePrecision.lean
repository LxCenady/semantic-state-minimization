import FutureTestsComputeClosure
import FutureTestsNets

/-! Precision for the actual executable family. The subset used in this
proof can depend on X. The program output does not. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}

noncomputable section
open scoped Classical
open Model
namespace Realizes
variable {G : Graph P d} {M : Model P d} (R : Realizes G M)

theorem sig_cont (p : Fin P) : Continuous (R.sig p) :=
  continuous_pi fun i => (R.output p i).continuous

theorem subset_distance :
    ∃ T : M.Family, ∀ p (x y : M.Point p),
      dist ((T p).sig x) ((T p).sig y) ≤ dist (R.sig p x) (R.sig p y) := by
  choose T h using R.subset_basis
  refine ⟨T,fun p x y => (dist_pi_le_iff dist_nonneg).mpr ?_⟩
  intro i
  obtain ⟨j,e⟩ := h p i
  rw [Tests.sig,Tests.sig,e]
  exact dist_le_pi_dist (R.sig p x) (R.sig p y) j

theorem comparison (T : M.Family) :
    ∃ C : ℝ, 0 < C ∧ ∀ p (x y : M.Point p),
      dist (R.sig p x) (R.sig p y) ≤ C * dist ((T p).sig x) ((T p).sig y) := by
  obtain ⟨A,ha,bound⟩ := M.all_osc_bounded
  obtain ⟨C,hc,h⟩ := oscillation_estimate T
  have pos : 0 < C := by linarith
  have pos' : 0 < A := by linarith
  refine ⟨C*A,mul_pos pos pos',fun p x y =>
    (dist_pi_le_iff (mul_nonneg (mul_pos pos pos').le dist_nonneg)).mpr ?_⟩
  intro i
  rw [Real.dist_eq]
  exact (h p (R.output p i) x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bound _ _) pos.le) dist_nonneg)

theorem decay (hf : M.Forgets) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ p (t : M.Exp p) (x y : M.Point p),
        |t.answer x - t.answer y| ≤ C * θ^t.path.len * dist (R.sig p x) (R.sig p y) := by
  obtain ⟨T,h⟩ := R.subset_distance
  obtain ⟨C,θ,pos,hθ,lt,g⟩ := exponential T hf
  exact ⟨C,θ,pos,hθ,lt,fun p t x y =>
    (g p t x y).trans (mul_le_mul_of_nonneg_left (h p x y) (by positivity))⟩

def nets (ε : ℝ) := Finset.univ.sup fun p => covering (R.sig p) ε

theorem compare_nets :
    ∃ (T : M.Family) (A : ℕ), 0 < A ∧ ∀ ε : ℝ, 0 < ε →
       largest T ε ≤ R.nets ε ∧ R.nets ε ≤ A * largest T ε := by
  obtain ⟨T,h⟩ := R.subset_distance
  obtain ⟨C,hC,hi⟩ := R.comparison T
  obtain ⟨A,hA,scale⟩ := largest_scale T (inv_pos.mpr hC)
  refine ⟨T,A,hA,fun ε he => ⟨?_,?_⟩⟩
  · apply (largest_iff T he).mpr
    intro p
    have le : covering (R.sig p) ε ≤ R.nets ε :=
      Finset.le_sup (f:=fun p => covering (R.sig p) ε) (Finset.mem_univ p)
    obtain ⟨rep,cov⟩ := (covering_net (R.sig_cont p) he).mono le
    refine ⟨rep,fun x => ?_⟩
    obtain ⟨i,b⟩ := cov x
    exact ⟨i,(h p x _).trans b⟩
  · apply Finset.sup_le
    intro p _
    apply Net.bound
    obtain ⟨rep,cov⟩ := (largest_iff T (mul_pos (inv_pos.mpr hC) he)).mp (scale ε he) p
    refine ⟨rep,fun x => ?_⟩
    obtain ⟨i,b⟩ := cov x
    exact ⟨i,(hi p x _).trans ((mul_le_mul_of_nonneg_left b hC.le).trans_eq
      (mul_inv_cancel_left₀ hC.ne' ε))⟩

theorem output_precision (hf : M.Forgets) :
    ∃ L U : ℕ, 0 < L ∧ 0 < U ∧ ∀ A : M.Start, DenseStart A → ∀ ε : ℝ, 0 < ε →
      IsLeast {m | feasible A ε m} (optimum A ε) ∧
      R.nets ε ≤ L * optimum A ε ∧ optimum A ε ≤ U * R.nets ε := by
  obtain ⟨T,K,hK,comp⟩ := R.compare_nets
  obtain ⟨L,U,hL,hU,b⟩ := precision T hf
  refine ⟨K*L,U,Nat.mul_pos hK hL,hU,?_⟩
  intro A hd ε he
  obtain ⟨lo,hi⟩ := comp ε he
  obtain ⟨below,above⟩ := b A hd ε he
  rw [mul_assoc]
  exact ⟨achieved A hf he,hi.trans (Nat.mul_le_mul_left K below),
    above.trans (Nat.mul_le_mul_left U lo)⟩

end Realizes
end
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.Realizes.decay
#print axioms SSM.FutureTests.Compute.Realizes.output_precision
