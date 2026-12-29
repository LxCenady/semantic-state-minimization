import TwoScaleSpace
import ExposedMachine

/-! Interfaces for families of actual closed histories. The fast families
are periodic transfers. The linear-cost pairs are provided by the certificate
construction and are uniform over every length with one common-past relation. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))


def Fast (v : Vec d) : Prop :=
  ∃ C : ℕ, ∀ (K m : ℕ), 0 < K → ∃ x : Fin (m+1) → M.Loop,
    (∀ i, (x i).word.length ≤ C*(K+m)) ∧
    (∀ i j, Match K (x i).word (x j).word) ∧
    ∀ i, val M M.o (x i).word =
      val M M.o (x 0).word + (i.val:ℚ) • v

def Slow (j : ℕ) (v : Vec d) : Prop :=
  ∃ (C t : ℕ), 0 < t ∧ ∀ l : ℕ, SamePast M j = SamePast M l →
    ∃ x y : M.Loop, x.word.length ≤ C * (l+1) ∧ Match (l+1) x.word y.word ∧
      val M M.o x.word - val M M.o y.word = (t:ℚ) • v

theorem fast_span : D M.step M.weight ≤ Submodule.span ℚ {v | Fast M v} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,s,cl,rfl⟩
  exact Submodule.subset_span (M.cycle_pack p s cl)

def scale (a b N K : ℕ) := (1 + N)^a * (1 + N/K)^b

def Grid (K N a b C : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → M.Loop),
    M.Packed K N x ∧ Function.Injective (fun i => val M M.o (x i).word) ∧
    scale a b N K ≤ C * Fintype.card I


end
end SSM.TwoScale

#print axioms SSM.TwoScale.fast_span
