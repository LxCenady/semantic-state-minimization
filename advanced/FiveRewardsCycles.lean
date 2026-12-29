import FiveRewardsResidual
import FiveRewardsMeaning

/-! Every pair-graph closed walk has discrepancy only in the positional
coordinate. A length-two cycle realizes its unit vector. -/
namespace SSM.FiveRewards
open SSM.CycleDefect SSM.VectorDefect Suffix

theorem same_suffix (v : Word) (p q : Q) (hl : last p.1 = last q.1)
    (ht : ten p.1 = ten q.1) :
    value p v 0 = value q v 0 ∧ value p v 1 = value q v 1 ∧ value p v 2 = value q v 2 := by
  induction v generalizing p q with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a v ih =>
    have h₁ : last (step p a).1 = last (step q a).1 := by simp [step,next_last]
    have h₂ : ten (step p a).1 = ten (step q a).1 := by simp [step,next_ten,hl]
    obtain ⟨x,y,z⟩ := ih _ _ h₁ h₂
    simp only [value,Pi.add_apply,x,y,z]
    cases a <;> simp [inc,hl,ht]

theorem same_run (v : Word) (p q : Q) (he : pending p.1 = pending q.1) :
    value p v 3 = value q v 3 ∧
      pending (run step p v).1 = pending (run step q v).1 := by
  induction v generalizing p q with
  | nil => exact ⟨rfl,he⟩
  | cons a v ih =>
    have h : pending (step p a).1 = pending (step q a).1 := by simp [step,next_pending,he]
    obtain ⟨x,y⟩ := ih _ _ h
    refine ⟨?_,y⟩
    simp only [value,Pi.add_apply,x]
    cases a <;> simp [inc,he]

/-- Different final run parities force the common label to consist entirely
of ones. In that case every pair takes two ones, with a possible carry. -/
theorem carry (v : Word) (p q : Q)
    (hne : pending (run step p v).1 ≠ pending (run step q v).1) :
    2 * value p v 3 + (pending (run step p v).1).toNat = v.length + (pending p.1).toNat := by
  induction v generalizing p q with
  | nil => simp [value,run]
  | cons a v ih =>
    cases a with
    | false =>
      have h : pending (step p false).1 = pending (step q false).1 := by
        simp [step,next_pending]
      exact False.elim (hne (same_run v _ _ h).2)
    | true =>
      have h := ih (step p true) (step q true) hne
      have trans : 2 * inc p true 3 + (pending (step p true).1).toNat =
          1 + (pending p.1).toNat := by
        simp only [step,next_pending]
        cases e : pending p.1 <;> simp [inc,e]
      rw [value,Pi.add_apply,run,List.length_cons]
      omega

theorem closed_run (v : Word) (p q : Q)
    (hp : run step p v = p) (hq : run step q v = q) :
    value p v 3 = value q v 3 := by
  by_cases h : pending p.1 = pending q.1
  · exact (same_run v p q h).1
  · have he : pending (run step p v).1 ≠ pending (run step q v).1 := by rwa [hp,hq]
    have x := carry v p q he
    have y := carry v q p (Ne.symm he)
    rw [hp] at x
    rw [hq] at y
    omega

theorem pair_return (v : Word) (p q : Q) :
    run (pairStep step) (p,q) v = (run step p v,run step q v) := by
  induction v generalizing p q with
  | nil => rfl
  | cons a v ih => exact ih _ _

theorem closed_short (v : Word) (p q : Q) (hp : run step p v = p) (hq : run step q v = q) :
    value p v 0 = value q v 0 ∧ value p v 1 = value q v 1 ∧ value p v 2 = value q v 2 := by
  by_cases h : v = []
  · subst v
    exact ⟨rfl,rfl,rfl⟩
  have len : 2 ≤ (v++v).length := by
    have := List.length_pos_of_ne_nil h
    rw [List.length_append]
    omega
  have eq := common_end p q (v++v)
  have same (t : Q) (ht : run step t v = t) : (v++v).foldl step t = t := by
    rw [← run_fold,run_append,ht,ht]
  rw [same p hp,same q hq] at eq
  exact same_suffix v p q (eq.1 (by omega)) (eq.2 len)

theorem D_upper : D step reward ≤ tailSpace 4 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨p,q⟩,v,h,rfl⟩ i hi
  rw [pair_return] at h
  obtain ⟨hp,hq⟩ := Prod.mk.inj h
  obtain ⟨x,y,z⟩ := closed_short v p q hp hq
  have d := closed_run v p q hp hq
  change (path step reward p v - path step reward q v) i = 0
  rw [Pi.sub_apply,path_value,path_value,sub_eq_zero]
  apply congrArg (fun k : ℕ => (k : ℚ))
  fin_cases i
  · exact x
  · exact y
  · exact z
  · exact d
  · simp at hi

theorem D_positional : unit 4 ∈ D step reward := by
  apply Submodule.subset_span
  refine ⟨((oz,true),(oz,false)),[true,false],rfl,?_⟩
  funext i
  rw [Pi.sub_apply,path_value,path_value]
  fin_cases i <;> norm_num [unit,Pi.single_apply,value,inc,step,last,ten,pending] <;> decide

theorem space_D : D step reward = tailSpace 4 := by
  apply le_antisymm D_upper
  apply contains_tail
  intro i h
  have e : i = 4 := Fin.ext (show i.val = 4 by omega)
  rw [e]
  exact D_positional

noncomputable def h := Module.finrank ℚ (D step reward)

theorem hard_rank : h = 1 := by rw [h,space_D,tail_dim]

theorem example_three (K : ℕ) (hK : 1 ≤ K) :
    (h,r K) = (1,if K = 1 then 4 else if K = 2 then 3 else 2) := by
  rw [hard_rank,residual_rank K hK]
  congr 1
  split_ifs <;> omega

end SSM.FiveRewards
#print axioms SSM.FiveRewards.space_D
#print axioms SSM.FiveRewards.example_three
