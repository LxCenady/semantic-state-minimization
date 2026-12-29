import RowsOutputUpper
import RowsOutputScale

/-! Theorem 6 for maximum savings, any maximizing dictionary, and the
complete winner set. The same positive constants work for all N and K. -/
namespace SSM.Rows.Menu
noncomputable section
open scoped Classical
open SSM.Window SSM.Exposed
variable {I A Y : Type} {L : ℕ} [Fintype I] [Fintype A] [Nonempty I]
    (d : I → Dictionary A L) {r : Reference d} {legal : (I → ℤ) → Y → Prop}

omit [Nonempty I] in
theorem projected_rank (r : Reference d) (K : ℕ) :
    rho (selected d r) K = Module.finrank ℚ
      ((((series d (projection d r)).imageSum)^[min (K+1) (Fintype.card (State d))]
        ((series d (projection d r)).band 0 (Fintype.card (State d)))).map
          (series d (projection d r)).project) :=
  rank d (projection d r) K

def Bounds (r : Reference d) (legal : (I → ℤ) → Y → Prop) :=
  ∃ U D : ℝ, 0 < U ∧ 0 < D ∧ ∀ N K : ℕ,
    ((Fintype.card (Storage d r N K):ℝ) ≤ U * realScale N K ^ rho (selected d r) K ∧
      ∃ (init : Storage d r N K) (step : Storage d r N K → Option A → Storage d r N K)
        (read : Storage d r N K → Table A → Y), ∀ w : Stream A, w.length ≤ N →
        legal (values d w) (read (w.foldl step init) (pooled K (rows w)))) ∧
    ∀ (S : Type) [Fintype S] (encode : Stream A → S) (read : S → ℕ → Table A → Y),
      Online K encode → Correct d legal N K encode read →
      realScale N K ^ rho (selected d r) K ≤ D * Fintype.card S

theorem output_bounds (task : Task d r legal) : Bounds d r legal := by
  obtain ⟨C,tests⟩ := separates d task
  have hp := lower_pos d C
  refine ⟨upperFactor d r + (1:ℝ), ((2:ℝ) * lowerFactor d C) ^ Fintype.card (maxima d),
    by positivity,by positivity,?_⟩
  intro N K
  refine ⟨⟨(scaled_upper d r N K).trans ?_, output_upper d task N K⟩,
    fun _ _ _ read online ok => scaled_lower d (r:=r) (C:=C) tests online read ok⟩
  apply mul_le_mul_of_nonneg_right (by linarith)
  unfold realScale
  positivity

theorem row_outputs :
    Bounds d none System.Value ∧ Nonempty (maxima d) ∧
    ∀ j : maxima d, Bounds d (some j) Separation.Wins ∧ Bounds d (some j) System.Winners := by
  obtain ⟨i,hi⟩ := maxima_nonempty d
  exact ⟨output_bounds d .value, ⟨⟨i,hi⟩⟩,
    fun j => ⟨output_bounds d (.choice j), output_bounds d (.winners j)⟩⟩

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.projected_rank
#print axioms SSM.Rows.Menu.row_outputs
