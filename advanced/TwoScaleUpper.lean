import TwoScaleMachine

/-! One uniform upper constant. The update ignores the public stream and the
readout needs only the table and the stored registers. Neither state cost
nor the represented answer charges for evaluating a decoding function. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

open SSM.Window

theorem width_bound (L N : ℕ) {K : ℕ} (hk : 0 < K) :
    width (L*N) K ≤ (2*L+1)*(1+N/K) := by
  have a : N < (1+N/K)*K := by
    rw [mul_comm,add_comm]
    exact Nat.lt_mul_div_succ _ hk
  have b : 2*(L*N) < (2*L+1)*(1+N/K)*K := by
    rw [mul_assoc (2*L+1),← mul_assoc 2]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ a.le)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.zero_lt_of_lt a))
  exact (Nat.div_lt_iff_lt_mul hk).mpr b

variable [Fintype Q] [Fintype A]

theorem slots_bound (u v L N : ℕ) {K : ℕ} (hk : 0 < K) :
    Fintype.card (Slots Q u v K N L) ≤
    (Fintype.card Q * ((2*L+1)^u * (2*L+1)^v)) * scale u v N K := by
  have a : width (L*N) 1 ≤ (2*L+1)*(1+N) := by
    simpa using width_bound L N (Nat.zero_lt_one)
  simp only [Slots, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [scale,mul_assoc (Fintype.card Q),mul_mul_mul_comm ((2*L+1)^u),← mul_pow,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left a _)
    (Nat.pow_le_pow_left (width_bound _ _ hk) _))

theorem upper_at (z : Q → Vec d) (j : ℕ) :
    ∃ C : ℕ, ∀ (K N : ℕ), 0 < K → SamePast M j = SamePast M (K-1) →
      ∃ (S : Type) (_ : Fintype S) (c : Machine A S),
      Blind c ∧ M.Outputs K N c id ∧
        Fintype.card S ≤ C * scale (h M) (r M z K - h M) N K := by
  obtain ⟨L,a,b,ha,hb,sep⟩ := coordinate_data M (V M z j) (D_le M z j)
  let v := Module.finrank ℚ (V M z j) - h M
  refine ⟨Fintype.card Q * ((2*L+1)^h M * (2*L+1)^v),?_⟩
  intro K N hk rel
  obtain ⟨f,hf⟩ := correct_slots M a b z hk rel ha hb sep N
  refine ⟨Slots Q (h M) v K N L,inferInstance,registers M a b K N L,
    blind M a b K N L,⟨fun s _ => f s,hf⟩,?_⟩
  rw [r,← V_congr M z rel]
  exact slots_bound (Q:=Q) _ _ _ _ hk

theorem upper (z : Q → Vec d) :
    ∃ C : ℕ, ∀ (K N : ℕ), 0 < K →
      ∃ (S : Type) (_ : Fintype S) (c : Machine A S),
      Blind c ∧ M.Outputs K N c id ∧
        Fintype.card S ≤ C * scale (h M) (r M z K - h M) N K := by
  let J := Set.range (SamePast M)
  let rep (i : J) : ℕ := i.prop.choose
  choose C spec using fun i : J => upper_at M z (rep i)
  refine ⟨Finset.univ.sup C,?_⟩
  intro K N hk
  let i : J := ⟨SamePast M (K-1),K-1,rfl⟩
  have eq : SamePast M (rep i) = SamePast M (K-1) := i.prop.choose_spec
  obtain ⟨S,f,c,hb,valid,le⟩ := spec i K N hk eq
  exact ⟨S,f,c,hb,valid,le.trans (Nat.mul_le_mul_right _
    (Finset.le_sup (f:=C) (Finset.mem_univ i)))⟩


end
end SSM.TwoScale

#print axioms SSM.TwoScale.upper
