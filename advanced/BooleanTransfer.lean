import BooleanSeparation

/-! Retraction at each fixed linear map, including its image space. -/
namespace SSM.BooleanTable
open SSM.FixedMatrix SSM.Semantic SSM.FaceTests SSM.Growth SSM.Adaptive
variable {m n k : ℕ} (P : Table m n)

theorem base_tests (S : Face n) (v : Space n) :
    (∀ t, base P S ⊆ maskSet P t → value P t (embed P v) = 0) ↔
      ∀ i, S ⊆ domain P i → score P i v = 0 := by
  simp only [base_mask,value,LinearMap.comp_apply,collapse_embed]
  constructor
  · intro tests i sub
    by_cases nz : ∃ j, row P i j ≠ 0
    · obtain ⟨j,h⟩ := nz
      obtain ⟨t,rfl⟩ := covers P h
      exact tests t sub
    · push_neg at nz
      simp [score,form,nz]
  · exact fun tests t sub => tests _ sub

theorem hidden_base (S : Face n) {v : Space n} (hv : On S v) :
    embed P v ∈ hidden (bit P) (base P S) ↔ v ∈ hidden (readTable P) S :=
  (bit_spec P _ _ (embed_on P hv)).trans
    ((base_tests P S v).trans (table_spec P S v hv).symm)

theorem restrict_online (B : Counter (size P) k) (h : Online (bit P) B) :
    Online (readTable P) (restrictMap P B) := by
  apply (online_iff _ _).mpr
  intro S v hv e
  exact (hidden_base P S hv).mp ((online_iff _ _).mp h _ _ (embed_on P hv) e)

theorem lift_online (A : Counter n k) (h : Online (readTable P) A) :
    Online (bit P) (raiseMap P A) := by
  apply (online_iff _ _).mpr
  intro S v hv e
  apply (bit_spec P S v hv).mpr
  intro t sub
  have hd := collapse_on P (on_grow sub hv)
  have mem := (online_iff _ _).mp h _ _ hd e
  exact (table_spec P _ _ hd).mp mem (index P t) (Finset.Subset.refl _)

theorem lift_iff (A : Counter n k) :
    Online (bit P) (raiseMap P A) ↔ Online (readTable P) A := by
  refine ⟨fun ok => ?_,lift_online P A⟩
  simpa only [retract] using restrict_online P _ ok

/-- Arbitrary feasible extensions need not agree with the canonical lift. -/
theorem all_maps (A : Counter n k) :
    (∃ B : Counter (size P) k, Online (bit P) B ∧ restrictMap P B = A) ↔
      Online (readTable P) A := by
  constructor
  · rintro ⟨B,h,rfl⟩
    exact restrict_online P B h
  · exact fun h => ⟨raiseMap P A,lift_online P A h,retract P A⟩

theorem width_iff (k : ℕ) :
    (∃ B : Counter (size P) k, Online (bit P) B) ↔ CompletionRankLE P k := by
  rw [← table_width]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨restrictMap P B,restrict_online P B h⟩
  · rintro ⟨A,h⟩
    exact ⟨raiseMap P A,lift_online P A h⟩

theorem completion_iff (k : ℕ) :
    CompletionRankLE (compile (bit P)) k ↔ CompletionRankLE P k :=
  (width_iff_completion (bit P) k).symm.trans (width_iff P k)

theorem least_iff (r : ℕ) : LeastRank (compile (bit P)) r ↔ LeastRank P r := by
  simp only [LeastRank,completion_iff]

end SSM.BooleanTable
#print axioms SSM.BooleanTable.all_maps
#print axioms SSM.BooleanTable.least_iff
