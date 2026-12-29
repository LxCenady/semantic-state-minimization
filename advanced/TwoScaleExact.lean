import TwoScaleSlow
import TwoScaleHistogram

/-! Intrinsic identification of the residual space. A single pair of
matching root loops witnesses a positive integer multiple of any rational
vector in the space. Conversely even matching just the table and final
state forces a difference into the space. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

variable [Fintype Q] [Fintype A] [Nonempty A]
    (z : Q → Vec d) (norm : Normal M.step (pay M) z)

include norm in
theorem exact_direction (j : ℕ) (v : Vec d) :
    v ∈ V M z j ↔ ∃ (x y : M.Loop) (t : ℕ), 0 < t ∧
      Match (j+1) x.word y.word ∧
      val M M.o x.word - val M M.o y.word = (t:ℚ) • v := by
  constructor
  · intro h
    obtain ⟨_,t,ht,works⟩ := slow M z norm j v h
    obtain ⟨x,y,_,same,eq⟩ := works j rfl
    exact ⟨x,y,t,ht,same,eq⟩
  · rintro ⟨x,y,t,ht,same,eq⟩
    have a := observation_space M z same.1.2.1 (x.closed.trans y.closed.symm)
    rw [eq] at a
    have ne : (t:ℚ) ≠ 0 := by positivity
    exact (Submodule.smul_mem_iff _ ne).mp a

include norm in
theorem exact_span (j : ℕ) :
    V M z j = Submodule.span ℚ {v | ∃ x y : M.Loop, Match (j+1) x.word y.word ∧
      val M M.o x.word - val M M.o y.word = v} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨x,y,t,ht,same,eq⟩ := (exact_direction M z norm j v).mp hv
    apply (Submodule.smul_mem_iff _ (by positivity : (t:ℚ) ≠ 0)).mp
    exact Submodule.subset_span ⟨x,y,same,eq⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,same,rfl⟩
    exact observation_space M z same.1.2.1 (x.closed.trans y.closed.symm)

end
end SSM.TwoScale

#print axioms SSM.TwoScale.exact_direction
#print axioms SSM.TwoScale.exact_span
