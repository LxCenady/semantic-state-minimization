import MapProbes
import MapAvoidDual

/-! Uniform support separation by a single common suffix. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n : ℕ}

theorem supp_sum (x y : Counts n) : supp (x+y) = supp x ∪ supp y := by
  ext
  simp [supp,Nat.add_eq_zero_iff]
  tauto

theorem face_mass (S : Face n) : mass (unitFace S) = S.card := by
  simp [mass,unitFace]

theorem axis (j : Fin n) : target {j} = Pi.basisFun ℚ (Fin n) j := by
  ext i
  simp [target,vec,unitFace,Pi.basisFun_apply,Pi.single_apply]

/-- If U contains a vector nonzero at i but is proper then it misses a
coordinate vector on the complementary face. -/
theorem off_axis (U : Submodule ℚ (Space n)) (proper : U ≠ ⊤)
    {v : Space n} (hv : v ∈ U) {i : Fin n} (hi : v i ≠ 0) :
    ∃ j : Fin n, j ≠ i ∧ target {j} ∉ U := by
  by_contra! axes
  apply proper
  apply Submodule.eq_top_iff'.mpr
  intro z
  let y := z - (z i / v i) • v
  have zero : y i = 0 := by simp [y,Pi.smul_apply,div_mul_cancel₀ _ hi]
  have on : y ∈ U := by
    rw [← (Pi.basisFun ℚ (Fin n)).sum_repr y]
    apply Submodule.sum_mem
    intro j _
    by_cases h : j = i
    · subst j
      simp [zero]
    · rw [← axis]
      exact U.smul_mem _ (axes j h)
  exact (Submodule.sub_mem_iff_left U (U.smul_mem _ hv)).mp on

theorem both_faces {x y z : Counts n} {i : Fin n}
    (hx : i ∉ supp x) (hy : i ∈ supp y) (hz : supp z = Finset.univ.erase i) :
    supp (x+z) = Finset.univ.erase i ∧ supp (y+z) = Finset.univ := by
  rw [supp_sum,supp_sum,hz]
  constructor <;> ext j <;> by_cases h : j = i <;> simp [h,hx,hy]

theorem padded_axes {i j : Fin n} (h : j ≠ i) (t : ℕ) :
    supp (unitFace (Finset.univ.erase i) + t • unitFace {j}) = Finset.univ.erase i := by
  ext k
  by_cases e : k = i
  · subst k
    simp [supp,unitFace,Ne.symm h]
  · simp [supp,unitFace,e]

variable (H : Family n)

/-- When one common face already detects the difference, use just the
two alignment probes even if the original supports differ. -/
theorem probe_separates {x y : Counts n} {S : Face n} (hx : On S x) (hy : On S y)
    (bad : vec y - vec x ∉ H S) :
    ∃ z, bit H (x+z) ≠ bit H (y+z) ∧ mass z ≤ (4*n+10)*(1+(mass x+mass y)) := by
  have miss := mt (two_probes H hx hy).mp bad
  push_neg at miss
  obtain ⟨t,ht,e⟩ := miss
  have le : t ≤ level x + 1 := by simp at ht; omega
  exact ⟨_,e,(suffix_budget x S t le).trans (Nat.mul_le_mul (by omega) (by omega))⟩

theorem support_step (reg : Regular H) {x y : Counts n} {i : Fin n}
    (hx : i ∉ supp x) (hy : i ∈ supp y) :
    ∃ z, bit H (x+z) ≠ bit H (y+z) ∧ mass z ≤ (4*n+10)*(1+(mass x+mass y)) := by
  let S := Finset.univ.erase i
  have par : S.card+1 = (Finset.univ : Face n).card :=
    Finset.card_erase_add_one (Finset.mem_univ i)
  by_cases hv : vec y - vec x ∈ H Finset.univ
  case neg =>
    exact probe_separates H (on_iff.mpr (Finset.subset_univ _)) (on_iff.mpr (Finset.subset_univ _)) hv
  by_cases top : H Finset.univ = ⊤
  · let z := suffix x S (level x)
    have hz : supp z = S := by
      simpa only [zero_add] using suffix_support x
        (show On S (0 : Counts n) from fun _ _ => rfl) (le_refl _)
    obtain ⟨xs,ys⟩ := both_faces hx hy hz
    have on : On S x := on_iff.mpr (fun j hj => Finset.mem_erase.mpr
      ⟨fun e => hx (e ▸ hj),Finset.mem_univ j⟩)
    refine ⟨z,?_,(suffix_budget x S _ (Nat.le_succ _)).trans
      (Nat.mul_le_mul (by omega) (by omega))⟩
    rw [bit,bit,xs,ys]
    exact dye_flip par (iff_of_true (aligned_hit H on (le_refl _))
      ⟨0,by rw [top]; exact Submodule.mem_top⟩)
  have nz : (vec y - vec x) i ≠ 0 := by
    simp [supp] at hx hy
    simp [vec,hx,hy]
  obtain ⟨j,ne,off⟩ := off_axis _ top hv nz
  have small : target {j} ∉ H S := fun h => off (reg.1 (Finset.subset_univ S) h)
  obtain ⟨t,ht,l,r⟩ := dual_avoid (H S) (H Finset.univ)
    (vec x + target S) (vec y + target S) (target S) (target Finset.univ)
    (target {j}) small off
  let z := unitFace S + t • unitFace {j}
  have hz : supp z = S := padded_axes ne t
  obtain ⟨xs,ys⟩ := both_faces hx hy hz
  refine ⟨z,?_,?_⟩
  · rw [bit,bit,xs,ys]
    apply dye_flip par
    have eq (a : Counts n) : vec (a+z) = vec a + target S + (t:ℚ) • target {j} := by
      simp only [z,vec_add,vec_scale,target,add_assoc]
    rw [eq,eq]
    exact iff_of_false l r
  · have c : S.card ≤ n := by simpa using Finset.card_le_univ S
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < 1 + (mass x + mass y) by omega))
    rw [mass_add,mass_smul,face_mass,face_mass,Finset.card_singleton,mul_one]
    omega

theorem support_separates (reg : Regular H) {x y : Counts n} (h : supp x ≠ supp y) :
    ∃ z, bit H (x+z) ≠ bit H (y+z) ∧ mass z ≤ (4*n+10)*(1+(mass x+mass y)) := by
  by_cases sub : supp y ⊆ supp x
  · obtain ⟨i,hx,hy⟩ := Finset.not_subset.mp (fun e => h (Finset.Subset.antisymm e sub))
    obtain ⟨z,eq,le⟩ := support_step H reg hy hx
    exact ⟨z,Ne.symm eq,by rwa [add_comm (mass x)]⟩
  obtain ⟨i,hy,hx⟩ := Finset.not_subset.mp sub
  exact support_step H reg hx hy

end
end SSM.MapCore

#print axioms SSM.MapCore.support_separates
