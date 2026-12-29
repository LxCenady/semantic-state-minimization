import MapCappedCover

/-! Every k-face requires its own row. A larger domain is forced to
annihilate every vector on it. -/
namespace SSM.MapCapped
noncomputable section
open scoped Classical
open Finset SSM.Semantic SSM.FixedMatrix SSM.FaceTests SSM.FaceAntichain SSM.MapCore
variable {n k m : ℕ} {P : Table m n}

def Same (k : ℕ) (P : Table m n) :=
  ∀ d : ℕ, ∀ A : Counter n d, Online (capped k) A ↔ Online (readTable P) A

theorem capped_good (v : Space n) :
    Good (capped k) v ↔ v = 0 ∨ k < (support v).card := by
  by_cases low : (support v).card ≤ k
  · simp [Good,below low,not_lt.mpr low]
  have gt := lt_of_not_ge low
  exact iff_of_true (above gt (on_support.mpr (Subset.refl _))) (.inr gt)

theorem same_iff : Same k P ↔ ∀ v : Space n,
    Good (readTable P) v ↔ v = 0 ∨ k < (support v).card := by
  constructor
  · intro h v
    rw [← capped_good]
    exact ⟨(transfers_iff _ _).mp (fun d A => (h d A).mpr) v,
      (transfers_iff _ _).mp (fun d A => (h d A).mp) v⟩
  · intro h d A
    simp only [online_good,capped_good,h]

def ones (S : Face n) : Space n := fun i => if i ∈ S then 1 else 0

theorem support_ones (S : Face n) : support (ones S) = S := by
  ext i
  simp [mem_support,ones]

theorem support_zero : support (0 : Space n) = ∅ := by ext; simp [mem_support]

theorem big_core {S : Face n} (big : k < S.card) :
    core (capped k) S = S := by
  have stable := (stable_iff (capped k) S).mpr ⟨ones S,
    (capped_good _).mpr (.inr (by rwa [support_ones])),support_ones S⟩
  exact Function.iterate_fixed stable _

theorem big_vanish (h : Same k P) (i : Fin m) (big : k < (domain P i).card)
    {v : Space n} (on : On (domain P i) v) : score P i v = 0 := by
  apply (transfers_table (capped k) P).mp (fun d A => (h d A).mp) i v
  rw [envelope,big_core big]
  exact above big on

theorem exact_row (h : Same k P) (pos : 0 < k) (S : ↥(layer n k)) :
    ∃ i, domain P i = S.val ∧ score P i (ones S.val) ≠ 0 := by
  have card := (in_layer _).mp S.property
  have bad : ¬ Good (readTable P) (ones S.val) := by
    rw [same_iff.mp h,support_ones,card]
    rintro (eq|lt)
    · have e := support_ones S.val
      rw [eq,support_zero] at e
      rw [← e,card_empty] at card
      omega
    · exact (lt_irrefl _ lt)
  rw [Good,support_ones] at bad
  have on := on_support.mpr (support_ones S.val).le
  have reject := mt ((table_spec P) _ _ on).mpr bad
  push_neg at reject
  obtain ⟨i,sub,ne⟩ := reject
  have small : (domain P i).card ≤ k :=
    le_of_not_gt fun big => ne (big_vanish h i big (on_grow sub on))
  exact ⟨i,(eq_of_subset_of_card_le sub (small.trans_eq card.symm)).symm,ne⟩

theorem embedding (h : Same k P) (pos : 0 < k) :
    ∃ f : ↥(layer n k) → Fin m, Function.Injective f ∧ ∀ S, domain P (f S) = S.val := by
  choose f hf using exact_row h pos
  refine ⟨f,?_,fun S => (hf S).1⟩
  intro S T e
  apply Subtype.ext
  rw [← (hf S).1,← (hf T).1,e]

theorem lower (h : Same k P) (pos : 0 < k) : n.choose k ≤ m := by
  obtain ⟨f,inj,_⟩ := embedding h pos
  simpa only [layer_card,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem wide_lower (h : Same k P) (wide : n ≤ k) : n ≤ m := by
  let M : Space n →ₗ[ℚ] (Fin m → ℚ) := LinearMap.pi (score P)
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro v e
    have ok : Good (readTable P) v :=
      (table_spec P _ _ (on_support.mpr (Subset.refl _))).mpr fun i _ => congrFun e i
    have le : (support v).card ≤ n := by simpa using card_le_univ (support v)
    exact ((same_iff.mp h v).mp ok).resolve_right (not_lt.mpr (le.trans wide))
  simpa [Space] using LinearMap.finrank_le_finrank_of_injective inj

end
end SSM.MapCapped
#print axioms SSM.MapCapped.lower
#print axioms SSM.MapCapped.wide_lower
