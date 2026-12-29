import FiveRewardsNormal

/-! Explicit witnesses for every surviving coordinate and every window. -/
namespace SSM.FiveRewards
open SSM.Certificates Suffix

theorem from_one {j : ℕ} {p q : Q} (h : Past.Block step j p q) :
    onOne p - onOne q ∈ V j := by
  apply Submodule.subset_span
  exact ⟨(⟨(p,q),h⟩,true),by simp [diff,corrected_one]⟩

theorem parity_block (j : ℕ) : Past.Block step j (zz,true) (zz,false) := by
  induction j with
  | zero => exact Past.Block.word [] rfl _ _
  | succ j ih => exact Past.image step (Past.Block.flip ih) false

theorem run_block (j : ℕ) (t : Bool) : Past.Block step j (odd,t) (even,t) := by
  induction j generalizing t with
  | zero => exact Past.Block.word [] rfl _ _
  | succ j ih =>
    cases t with
    | false => exact Past.image step (Past.Block.flip (ih true)) true
    | true => exact Past.image step (Past.Block.flip (ih false)) true

theorem parity_mem (j : ℕ) : unit 4 ∈ V j := by
  have e : unit 4 = (2 : ℚ) • (onOne (zz,true) - onOne (zz,false)) := by
    funext i
    fin_cases i <;> norm_num [unit,Pi.single_apply,onOne,last,ten,pending] <;> decide
  rw [e]
  exact (V j).smul_mem _ (from_one (parity_block j))

theorem run_mem (j : ℕ) : unit 3 ∈ V j := by
  have e : unit 3 = (3 : ℚ) • (onOne (odd,false) - onOne (even,false)) := by
    funext i
    fin_cases i <;> norm_num [unit,Pi.single_apply,onOne,last,ten,pending] <;> decide
  rw [e]
  exact (V j).smul_mem _ (from_one (run_block j false))

theorem ten_mem (j : ℕ) (h : j ≤ 1) : unit 2 ∈ V j := by
  have b : Past.Block step j (oz,false) (zz,false) := by
    interval_cases j
    · exact Past.Block.word [] rfl _ _
    · exact Past.Block.word [false] rfl (zo,true) (zz,true)
  have e : unit 2 = (2 : ℚ) • (onOne (oz,false) - onOne (zz,false)) := by
    funext i
    fin_cases i <;> norm_num [unit,Pi.single_apply,onOne,last,ten,pending] <;> decide
  rw [e]
  exact (V j).smul_mem _ (from_one b)

theorem last_mem : unit 1 ∈ V 0 := by
  have b : Past.Block step 0 (even,false) (zz,false) := Past.Block.word [] rfl _ _
  have e : unit 1 = (2 : ℚ) • (onOne (even,false) - onOne (zz,false)) +
      (1/2 : ℚ) • unit 2 := by
    funext i
    fin_cases i <;> norm_num [unit,Pi.single_apply,onOne,last,ten,pending,Fin.ext_iff]
  rw [e]
  exact (V 0).add_mem ((V 0).smul_mem _ (from_one b))
    ((V 0).smul_mem _ (ten_mem 0 (by decide)))

theorem space_V (j : ℕ) : V j = tailSpace (min (j+1) 3) := by
  apply le_antisymm (upper_V j)
  apply contains_tail
  intro i hi
  fin_cases i <;> simp at hi
  · have h : j = 0 := by omega
    subst j
    exact last_mem
  · exact ten_mem j (by omega)
  · exact run_mem j
  · exact parity_mem j

theorem residual_rank (K : ℕ) (h : 1 ≤ K) : r K = 5 - min K 3 := by
  rw [r,space_V,tail_dim,Nat.sub_add_cancel h]

end SSM.FiveRewards
#print axioms SSM.FiveRewards.space_V
#print axioms SSM.FiveRewards.residual_rank
