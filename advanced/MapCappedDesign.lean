import MapCappedLower

/-! A table with one specified nonzero per row. The other k−1 entries
in its domain are specified zeros. Every column outside is blank. -/
namespace SSM.MapCapped
noncomputable section
open scoped Classical
open Finset SSM.Semantic SSM.FixedMatrix SSM.FaceTests SSM.FaceAntichain SSM.MapCore
variable {n k m : ℕ} {P : Table m n}

def design (e : ↥(layer n k) ≃ Fin m) (p : ↥(layer n k) → Fin n)
    (c : ↥(layer n k) → ℚ) : Table m n := fun r j =>
  let S := e.symm r
  if j ∈ S.val then some (if j = p S then c S else 0) else none

def NormalForm (k : ℕ) (P : Table m n) :=
  ∃ (e : ↥(layer n k) ≃ Fin m) (p : ↥(layer n k) → Fin n) (c : ↥(layer n k) → ℚ),
    Hits p ∧ (∀ S, c S ≠ 0) ∧ P = design e p c

variable (e : ↥(layer n k) ≃ Fin m) (p : ↥(layer n k) → Fin n) (c : ↥(layer n k) → ℚ)

theorem design_domain (S : ↥(layer n k)) :
    domain (design e p c) (e S) = S.val := by
  ext j
  by_cases h : j ∈ S.val <;> simp [in_domain,design,h]

theorem design_score (S : ↥(layer n k)) (mem : p S ∈ S.val) (v : Space n) :
    score (design e p c) (e S) v = c S * v (p S) := by
  change (∑ j, ((design e p c (e S) j).getD 0) * v j) = _
  rw [sum_eq_single (p S)]
  · simp [design,mem]
  · intro j _ h
    by_cases g : j ∈ S.val <;> simp [design,h,g]
  · simp

theorem hits_suffice (cover : Hits p) (nz : ∀ S, c S ≠ 0) :
    Same k (design e p c) := by
  apply same_iff.mpr
  intro v
  rw [Good,table_spec _ _ _ (on_support.mpr (Subset.refl _))]
  constructor
  · intro tests
    by_cases zero : v = 0
    · exact .inl zero
    refine .inr (lt_of_not_ge fun le => ?_)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
    obtain ⟨S,sub,hit⟩ := cover.2 (support v) ⟨i,mem_support.mpr hi⟩ le
    have bad := tests (e S) (by rwa [design_domain])
    rw [design_score e p c S (cover.1 S)] at bad
    exact (mul_ne_zero (nz S) (mem_support.mp hit)) bad
  · rintro (rfl|big) i sub
    · exact map_zero _
    · obtain ⟨S,rfl⟩ := e.surjective i
      rw [design_domain] at sub
      exact False.elim (not_le.mpr big ((card_le_card sub).trans_eq ((in_layer _).mp S.property)))

theorem upper (pos : 0 < k) (lt : k < n) :
    ∃ P : Table (n.choose k) n, Same k P := by
  obtain ⟨p,h⟩ := selector pos lt
  exact ⟨_,hits_suffice (Fintype.equivFinOfCardEq (layer_card n k)) p (fun _ => 1)
    h (fun _ => one_ne_zero)⟩

theorem exact_minimum (pos : 0 < k) (lt : k < n) :
    IsLeast {m : ℕ | ∃ P : Table m n, Same k P} (n.choose k) := by
  refine ⟨upper pos lt,?_⟩
  rintro m ⟨P,h⟩
  exact lower h pos

end
end SSM.MapCapped
#print axioms SSM.MapCapped.exact_minimum
