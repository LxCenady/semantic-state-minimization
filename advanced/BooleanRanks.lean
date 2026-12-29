import BooleanTransfer

/-! Classify the rank on every face after adding the private markers. -/
namespace SSM.BooleanTable
noncomputable section
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests SSM.Adaptive
variable {m n : ℕ} (P : Table m n)

def cut (S : Face n) : Counter n n :=
  LinearMap.pi fun j => if j ∈ S then LinearMap.proj j else 0

theorem cut_apply (S : Face n) (v : Space n) :
    cut S v = fun j => if j ∈ S then v j else 0 := by
  funext j
  by_cases h : j ∈ S <;> simp [cut,h]

theorem cut_on (S : Face n) (v : Space n) : On S (cut S v) := by
  intro j hj
  simp only [cut_apply,if_neg hj]

theorem cut_id {S : Face n} {v : Space n} (hv : On S v) : cut S v = v := by
  funext j
  simp only [cut_apply]
  split
  · rfl
  · exact (hv j (by assumption)).symm

theorem cut_base (S : Face n) (v : Space (size P)) :
    cut (base P S) v = embed P (cut S (project P v)) := by
  funext a
  rcases split_letters P a with ⟨j,rfl⟩|⟨t,rfl⟩
  · simp only [embed_old,cut_apply,old_mem]
    rfl
  · simp only [embed_mark,cut_apply,if_neg (mark_out P t S)]

theorem rank_by_tests {V : Type} [AddCommGroup V] [Module ℚ V]
    (T : Face (size P)) (B : Space (size P) →ₗ[ℚ] V)
    (test : ∀ v, (∀ t, T ⊆ maskSet P t → value P t (cut T v) = 0) ↔ B v = 0) :
    (block (compile (bit P)) T).rank = Module.finrank ℚ (LinearMap.range B) := by
  let A := (block (compile (bit P)) T).mulVecLin
  have ker : LinearMap.ker A = LinearMap.ker B := by
    apply Submodule.ext
    intro v
    simp only [A,LinearMap.mem_ker,block_eq_hidden,compile_hidden]
    rw [← cut_apply,bit_spec P _ _ (cut_on T v),test]
  have a := A.finrank_range_add_finrank_ker
  rw [ker] at a
  exact Nat.add_right_cancel (a.trans B.finrank_range_add_finrank_ker.symm)

theorem base_rank (S : Face n) :
    (block (compile (bit P)) (base P S)).rank = (block P S).rank := by
  have onto : LinearMap.range (project P) = ⊤ :=
    LinearMap.range_eq_top.mpr (fun v => ⟨embed P v,funext (embed_old P v)⟩)
  rw [rank_by_tests P _ ((block P S).mulVecLin.comp (project P)),
    LinearMap.range_comp_of_range_eq_top _ onto]
  · rfl
  · intro v
    rw [cut_base,base_tests,LinearMap.comp_apply,projected,cut_apply]

theorem dead_rank (T : Face (size P)) (dead : ∀ t, ¬ T ⊆ maskSet P t) :
    (block (compile (bit P)) T).rank = 0 := by
  rw [rank_by_tests P T (0 : Test (size P)),LinearMap.range_zero,finrank_bot]
  intro v
  simp [dead]

theorem marked_rank {T : Face (size P)} {t : Tag P} (ht : mark P t ∈ T)
    (valid : T ⊆ maskSet P t) : (block (compile (bit P)) T).rank = 1 := by
  let B := (value P t).comp (cut T)
  have onto : LinearMap.range B = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨(a / (-row P (index P t) (pivot P t))) •
      (Pi.single (mark P t) 1 : Space _),?_⟩
    rw [map_smul,smul_eq_mul]
    simp only [B,LinearMap.comp_apply,cut_id (unit_on ht (1:ℚ)),value_mark]
    exact div_mul_cancel₀ _ (neg_ne_zero.mpr (pivot_ne P t))
  rw [rank_by_tests P T B,onto,finrank_top,Module.finrank_self]
  intro v
  constructor
  · exact fun h => h t valid
  · intro h u sub
    rw [← (mark_mask P t u).mp (sub ht)]
    exact h

theorem positive (t : Tag P) : 1 ≤ q P := by
  have good : Distinguished (readTable P) {pivot P t} := by
    apply (distinguished (table_spec P) _).mpr
    intro v hv eq
    have single : v = v (pivot P t) • (Pi.single (pivot P t) 1 : Space n) := by
      funext j
      by_cases e : j = pivot P t
      · simp [e]
      · simp [Pi.single_eq_of_ne e,hv j (by simpa using e)]
    have h := eq (index P t) (Finset.singleton_subset_iff.mpr (pivot_valid P t))
    rw [single,map_smul,smul_eq_mul,score,form_basis] at h
    rw [single,(mul_eq_zero.mp h).resolve_right (pivot_ne P t),zero_smul]
  simpa only [Finset.card_singleton,table_degree] using distinguished_le _ _ good

theorem unmarked {T : Face (size P)} (off : ¬ ∃ t, mark P t ∈ T) :
    ∃ S : Face n, base P S = T := by
  refine ⟨Finset.univ.filter (fun j => old P j ∈ T),?_⟩
  ext a
  rcases split_letters P a with ⟨j,rfl⟩|⟨t,rfl⟩
  · simp only [old_mem,Finset.mem_filter,Finset.mem_univ,true_and]
  · simp only [mark_out,show mark P t ∉ T from fun h => off ⟨t,h⟩]

theorem degree_eq : degree (bit P) = q P := by
  unfold degree q
  apply le_antisymm
  · apply Finset.sup_le
    intro T _
    by_cases h : ∃ t, mark P t ∈ T
    · obtain ⟨t,ht⟩ := h
      by_cases valid : T ⊆ maskSet P t
      · rw [marked_rank P ht valid]
        exact positive P t
      · have dead : ∀ u, ¬ T ⊆ maskSet P u := by
          intro u sub
          exact valid (((mark_mask P t u).mp (sub ht)).symm ▸ sub)
        rw [dead_rank P T dead]
        exact Nat.zero_le _
    · obtain ⟨S,rfl⟩ := unmarked P h
      rw [base_rank P]
      exact Finset.le_sup (f:=fun U => (block P U).rank) (Finset.mem_univ S)
  · apply Finset.sup_le
    intro S _
    rw [← base_rank P]
    exact Finset.le_sup (f:=fun T => (block (compile (bit P)) T).rank)
      (Finset.mem_univ (base P S))

end
end SSM.BooleanTable
#print axioms SSM.BooleanTable.base_rank
#print axioms SSM.BooleanTable.degree_eq
