import MapSupport

/-! The exact future equivalence and a finite-horizon state lower bound
for the support bit. No semilinearity assumption is used. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n : ℕ}

open SSM.Growth

variable (H : Family n)

theorem bit_future_iff (reg : Regular H) {x y : Counts n} :
    Future (bit H) x y ↔ supp x = supp y ∧ vec y - vec x ∈ H (supp x) := by
  constructor
  · intro fut
    have same : supp x = supp y := by
      by_contra ne
      obtain ⟨z,hz,_⟩ := support_separates H reg ne
      exact hz (fut z)
    refine ⟨same,(two_probes H (on_iff.mpr (Finset.Subset.refl (supp x)))
      (on_iff.mpr same.symm.le)).mp ?_⟩
    exact fun _ _ => fut _
  · rintro ⟨same,h⟩ z
    rw [bit,bit,supp_sum,supp_sum,← same,dye_same]
    apply hit_translate
    rw [vec_add,vec_add,add_sub_add_right_eq_sub]
    exact reg.1 Finset.subset_union_left h

theorem bit_short_suffix (reg : Regular H) (x y : Counts n)
    (bad : ¬ Future (bit H) x y) :
    ∃ z, bit H (x+z) ≠ bit H (y+z) ∧ mass z ≤ (4*n+10)*(1+(mass x+mass y)) := by
  by_cases h : supp x = supp y
  · exact probe_separates H (on_iff.mpr (Finset.Subset.refl _)) (on_iff.mpr h.symm.le)
      (fun e => bad ((bit_future_iff H reg).mpr ⟨h,e⟩))
  exact support_separates H reg h

theorem bit_bounded_reflection (reg : Regular H) (L N : ℕ)
    (budget : (3*(4*n+10)+1)*N ≤ L)
    {C : Type} (init : C) (update : C → Fin n → C) (read : C → Bool)
    (ok : Correct (bit H) init update read L) :
    Reflects (bit H) (fun w => w.foldl update init) N :=
  bounded_reflection (bit H) _ (bit_short_suffix H reg) L N budget init update read ok

/-- The same constant works at every finite horizon, even if a new
machine is selected at each horizon. -/
theorem bit_finite_horizon_lower (reg : Regular H) :
    ∃ B : ℕ, ∀ L : ℕ, ∀ (C : Type) [DecidableEq C] (init : C)
      (update : C → Fin n → C) (read : C → Bool), Correct (bit H) init update read L →
      (L+1)^degree (bit H) ≤ B * reached (fun w => w.foldl update init) L := by
  let D := 3*(4*n+10)+1
  let f := bit H
  refine ⟨D^degree f * overhead f,?_⟩
  intro L C _ init update read ok
  let N := L / D
  have budget : D*N ≤ L := Nat.mul_div_le L D
  have up : L+1 ≤ D*(N+1) := Nat.lt_mul_div_succ L (show 0 < D from Nat.succ_pos _)
  have refle := bit_bounded_reflection H reg L N budget init update read ok
  let state := fun w : Word n => w.foldl update init
  have sub : words n N ⊆ words n L := by
    intro w hw
    exact (mem_words w L).mpr (((mem_words w N).mp hw).trans (Nat.div_le_self _ _))
  have mono : reached state N ≤ reached state L :=
    Finset.card_le_card (Finset.image_subset_image sub)
  calc
    _ ≤ (D*(N+1))^degree f := Nat.pow_le_pow_left up _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact Nat.mul_le_mul_left _ ((state_lower f state N refle).trans (Nat.mul_le_mul_left _ mono))

end
end SSM.MapCore

#print axioms SSM.MapCore.bit_future_iff
#print axioms SSM.MapCore.bit_short_suffix
#print axioms SSM.MapCore.bit_finite_horizon_lower
