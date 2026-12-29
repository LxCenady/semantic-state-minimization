import RelativeUpper
import RelativeLower
import RelativeOrdinal

/-! Sharp growth, composition of migration budgets, and two different zero tests. -/
namespace SSM.Relative
noncomputable section
open SSM.Semantic SSM.Growth
open scoped Classical BigOperators
variable {n : ℕ} {Y Z : Type} (f : Counts n → Y) (g : Counts n → Z)

theorem relative_growth :
    ∃ C D : ℕ, ∀ N : ℕ, (N+1)^cost f g ≤ D * ambiguity f g N ∧
      ambiguity f g N ≤ C * (N+1)^cost f g := by
  obtain ⟨C,hC⟩ := upper f g
  obtain ⟨D,hD⟩ := lower f g
  exact ⟨C,D,fun N => ⟨hD N,hC N⟩⟩

theorem exponent_le (d C : ℕ) (h : ∀ N, ambiguity f g N ≤ C * (N+1)^d) :
    cost f g ≤ d := by
  obtain ⟨D,hD⟩ := lower f g
  let N := D*C
  have z : (N+1)^cost f g ≤ N*(N+1)^d := by
    apply (hD N).trans
    rw [show N*(N+1)^d = D*(C*(N+1)^d) by unfold N; ring]
    exact Nat.mul_le_mul_left _ (h N)
  by_contra! ne
  have small := (Nat.pow_le_pow_right (show 0 < N+1 by omega)
    (show d+1 ≤ cost f g from ne)).trans z
  rw [pow_succ'] at small
  exact (not_lt.mpr small) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) (by positivity))

theorem bounded_iff :
    cost f g = 0 ↔ ∃ K, ∀ N, CanSend f g N K := by
  simp only [exact]
  constructor
  · intro hc
    obtain ⟨C,hC⟩ := upper f g
    exact ⟨C,fun N => by simpa [hc] using hC N⟩
  · rintro ⟨K,hK⟩
    exact Nat.eq_zero_of_le_zero (exponent_le f g 0 K fun N => by simpa using hK N)

theorem free_iff :
    (∀ N, CanSend f g N 1) ↔ ∀ x y, Future f x y → Future g x y := by
  constructor
  · intro h x y e
    obtain ⟨enc,dec,ok⟩ := h (max (mass x) (mass y))
    obtain ⟨lx,ex⟩ := ok x (le_max_left _ _)
    obtain ⟨ly,ey⟩ := ok y (le_max_right _ _)
    apply (residual_eq _ _ _).mp
    rw [← ex,← ey,(residual_eq _ _ _).mpr e,show enc x = enc y by omega]
  · intro h N
    have fact : ∃ d : (Counts n → Y) → Counts n → Z, ∀ x, d (residual f x) = residual g x :=
      decoder (residual f) (residual g)
        (fun x y eq => (residual_eq _ _ _).mpr (h x y ((residual_eq _ _ _).mp eq)))
    obtain ⟨d,hd⟩ := fact
    exact ⟨fun _ => 0,fun s _ => d s,fun x _ => ⟨Nat.zero_lt_one,hd x⟩⟩

variable {W : Type} (h : Counts n → W)

theorem through (N : ℕ) :
    ambiguity f h N ≤ ambiguity f g N * ambiguity g h N := by
  refine Finset.sup_le fun a _ => ?_
  let cod := Finset.range (ambiguity f g N) ×ˢ Finset.range (ambiguity g h N)
  let get (k : ℕ × ℕ) := recover g h (recover f g (residual f a) k.1) k.2
  have sur : Set.SurjOn get ↑cod ↑(fibre f h N a) := by
    intro v hv
    obtain ⟨x,hx,eq,rfl⟩ := (mem_fibre _ _ _ _ _).mp hv
    refine ⟨(ordinal f g x,ordinal g h x),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (ordinal_bound _ _ _ hx),Finset.mem_range.mpr
        (ordinal_bound _ _ _ hx)⟩,?_⟩
    simp only [get,← (residual_eq _ _ _).mpr eq,read]
  simpa only [cod, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_surjOn get sur

theorem triangle : cost f h ≤ cost f g + cost g h := by
  obtain ⟨C,hC⟩ := upper f g
  obtain ⟨D,hD⟩ := upper g h
  apply exponent_le f h _ (C*D)
  intro N
  rw [pow_add,mul_mul_mul_comm]
  exact (through _ _ _ N).trans (Nat.mul_le_mul (hC _) (hD _))

#print axioms relative_growth
#print axioms fixed_bits_iff
#print axioms ordinal_bound
#print axioms update
#print axioms read
#print axioms bounded_iff
#print axioms free_iff
#print axioms triangle

end
end SSM.Relative
