import TwoScaleRead
import TwoScaleExact
import TwoScaleGrid
import ExposedScale

/-! Two memory scales for the exact vector answer. Both minima are attained.
The lower and upper constants are simultaneous over horizons and window
sizes. When h is zero there is no lower-bound restriction on N. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

theorem packed_cost {K N a b C n : ℕ} (g : Grid M K N a b C)
    (ok : n ∈ oracleCosts M K N) : scale a b N K ≤ C*n := by
  obtain ⟨I,fi,x,⟨len,same⟩,inj,vol⟩ := g
  obtain ⟨S,fs,c,rfl,read,works⟩ := ok
  refine vol.trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective
    (fun i => c.state K (x i).word) ?_))
  intro i j eq
  have a1 := works _ (len i)
  have a2 := works _ (len j)
  simp only [Machine.reply,id_eq] at a1 a2
  have p := (same i j).1
  dsimp only at eq
  rw [eq,p.1,p.2.1] at a1
  apply inj
  funext k
  simp only [val,System.total_path,a1.symm.trans a2]

variable [Fintype Q] [Fintype A] [Nonempty A]
    (z : Q → Vec d) (norm : Normal M.step (pay M) z)

include norm in
theorem sandwich :
    ∃ (W : ℕ) (U D : ℝ), 0 < W ∧ 0 < U ∧ 0 < D ∧ ∀ K N : ℕ, 0 < K →
    (strictMin M K N:ℝ) ≤ U * realScale (h M) (r M z K - h M) N K ∧
    (h M = 0 ∨ W*K ≤ N →
      realScale (h M) (r M z K - h M) N K ≤ D * (oracleMin M K N:ℝ)) := by
  obtain ⟨C,build⟩ := upper M z
  obtain ⟨B,pos,pack⟩ := grids M z (slow M z norm)
  refine ⟨B,(↑(C+1):ℝ),(2:ℝ)^d * B,pos,by positivity,by positivity,?_⟩
  intro K N hk
  let b := r M z K - h M
  constructor
  · obtain ⟨S,fs,c,hb,ok,le⟩ := build K N hk
    have hle : strictMin M K N ≤ (C+1)*scale (h M) b N K :=
      (Nat.sInf_le (to_strict M hk hb ok)).trans (le.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ C)))
    apply le_trans (b:=(↑(C+1):ℝ) * (scale (h M) b N K:ℝ))
    · exact_mod_cast hle
    · exact mul_le_mul_of_nonneg_left (scale_le_real _ _ _ _ hk) (by positivity)
  · intro range
    have card := packed_cost M (pack K N hk range) (least M K N hk).2.1.1
    have dim : b ≤ d := (Nat.le_add_left b _).trans (System.ranks_le M z K)
    rw [mul_assoc]
    refine (real_le_scale _ _ _ _ hk).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) dim)
      (by exact_mod_cast card) (by positivity) (by positivity)

include norm in
theorem optimal :
    ∃ (W : ℕ) (U D : ℝ), 0 < W ∧ 0 < U ∧ 0 < D ∧ ∀ K N : ℕ, 0 < K →
    (h M = 0 ∨ W*K ≤ N) →
    (strictMin M K N:ℝ) ≤ U * realScale (h M) (r M z K - h M) N K ∧
    realScale (h M) (r M z K - h M) N K ≤ D * (strictMin M K N:ℝ) := by
  obtain ⟨W,U,D,hW,hU,hD,h⟩ := sandwich M z norm
  refine ⟨W,U,D,hW,hU,hD,?_⟩
  intro K N hk range
  exact ⟨(h K N hk).1,((h K N hk).2 range).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (least M K N hk).2.2.2) hD.le)⟩

theorem theorem_two :
    ∃ (z : Q → Vec d) (W : ℕ) (U D : ℝ),
    z M.o = 0 ∧ Normal M.step (pay M) z ∧ 0 < W ∧ 0 < U ∧ 0 < D ∧
    ∀ K N : ℕ, 0 < K →
      h M ≤ r M z K ∧ (Fintype.card Q ≤ K → r M z K = r M z (Fintype.card Q)) ∧
      (strictMin M K N:ℝ) ≤ U * realScale (h M) (r M z K - h M) N K ∧
      (h M = 0 ∨ W*K ≤ N →
        realScale (h M) (r M z K - h M) N K ≤ D * (oracleMin M K N:ℝ)) := by
  obtain ⟨z,zero,norm⟩ := normalize M.step (connected M) M.o (pay M)
  obtain ⟨W,U,D,hW,hU,hD,h⟩ := sandwich M z norm
  exact ⟨z,W,U,D,zero,norm,hW,hU,hD,fun K N hk =>
    ⟨ranks M z K,r_stable M z K,h K N hk⟩⟩

end
end SSM.TwoScale

#print axioms SSM.TwoScale.sandwich
#print axioms SSM.TwoScale.optimal
#print axioms SSM.TwoScale.theorem_two
