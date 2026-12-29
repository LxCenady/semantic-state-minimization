import FiveRewards

/-! Coordinate spaces used for exact ranks of the five-reward example. -/
namespace SSM.FiveRewards

def tailSpace (k : ℕ) : Submodule ℚ Vec where
  carrier := {x | ∀ i : Fin 5, i.val < k → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := fun r _ hx i hi => by rw [Pi.smul_apply,hx i hi,smul_zero]

def tailEquiv (k : ℕ) : tailSpace k ≃ₗ[ℚ] (Fin (5-k) → ℚ) where
  toFun x i := x.val ⟨i.val+k,by omega⟩
  invFun y := ⟨fun i => if h : i.val < k then 0 else y ⟨i.val-k,by omega⟩,
    fun i h => dif_pos h⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    dsimp only
    split
    · rename_i h
      exact (x.property i h).symm
    · exact congrArg x.val (Fin.ext (by dsimp; omega))
  right_inv := by
    intro y
    funext i
    dsimp only
    split
    · omega
    · exact congrArg y (Fin.ext (by dsimp; omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tail_dim (k : ℕ) : Module.finrank ℚ (tailSpace k) = 5 - k := by
  rw [(tailEquiv k).finrank_eq,Module.finrank_pi,Fintype.card_fin]

def unit (i : Fin 5) : Vec := Pi.single i 1

theorem contains_tail (k : ℕ) (X : Submodule ℚ Vec) (h : ∀ i : Fin 5, k ≤ i.val → unit i ∈ X) :
    tailSpace k ≤ X := by
  intro x hx
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : k ≤ i.val
  · have e : Pi.single i (x i) = x i • unit i := by
      funext j
      by_cases h : j = i
      · subst j
        simp [unit]
      · simp [unit,Pi.single_eq_of_ne h]
    rw [e]
    exact X.smul_mem _ (h i hi)
  · rw [hx i (lt_of_not_ge hi),Pi.single_zero]
    exact X.zero_mem

end SSM.FiveRewards
#print axioms SSM.FiveRewards.tail_dim
#print axioms SSM.FiveRewards.contains_tail
