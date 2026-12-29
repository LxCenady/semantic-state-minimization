import AsyncLower
import AsyncGrid

/-! Theorem 8 (Exact joint count) for independently addressed scalar writes. -/
namespace SSM.Async
noncomputable section
open scoped Classical

variable {I : Type} (p : I → Cell)

abbrev Memory := ∀ i, (p i).Grid

def quantizer : Code I (Memory p) where
  initial i := (p i).first
  step i v s j := if j = i then (p j).update v (s j) else s j
  read s i := (p i).center (s i)

theorem accurate (A : I → Set ℝ) (legal : ∀ i, A i ⊆ full I i) :
    (quantizer p).Correct A p := by
  intro w hw i
  induction w with
  | nil =>
    change |(p i).center (p i).first - 0| ≤ (p i).ε
    simp [Cell.first,Cell.center,abs_of_pos (p i).pos]
  | cons a w ih =>
    obtain ⟨j,v⟩ := a
    obtain ⟨hv,hist⟩ := legal_cons.mp hw
    have prior := ih hist
    rw [Code.run,truth]
    change |(p i).center (if i = j then (p i).update v ((quantizer p).run w i)
      else (quantizer p).run w i) - _| ≤ _
    by_cases e : i = j
    · subst j
      simp only [↓reduceIte]
      exact (p i).invariant (legal i hv) prior
    · simpa only [if_neg e] using prior

variable [Fintype I]

theorem memory_size : Fintype.card (Memory p) = ∏ i, (p i).count := by
  rw [Fintype.card_pi]
  simp only [Cell.Grid,Fintype.card_fin,Cell.count,Nat.add_comm]

/-- The count is exact *on reachable labels*. One fixed quantizer
attains the minimum for every alphabet between the test set and the full
unit interval, with all other joint state representations allowed. -/
theorem optimal :
    (∀ i, (p i).alphabet.card ≤ 2*(p i).count-2 ∧ tests p i ⊆ full I i) ∧
    Fintype.card (Memory p) = ∏ i, (p i).count ∧
    ∀ A : I → Set ℝ, (∀ i, tests p i ⊆ A i) → (∀ i, A i ⊆ full I i) →
      (quantizer p).Correct A p ∧
      Nat.card ((quantizer p).reached A) = ∏ i, (p i).count ∧
      ∀ (S : Type) (m : Code I S), m.Correct A p → (m.reached A).Finite →
        ∏ i, (p i).count ≤ Nat.card (m.reached A) := by
  refine ⟨fun i => ⟨(p i).card_alphabet,(p i).alphabet_subset⟩,memory_size p,?_⟩
  intro A incl legal
  have works := accurate p A legal
  refine ⟨works,le_antisymm ?_ ((quantizer p).lower A p works incl (Set.toFinite _)),
    fun _ m ok => m.lower A p ok incl⟩
  rw [Nat.card_eq_fintype_card,← memory_size]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem interval_optimum :
    (quantizer p).Correct (full I) p ∧
    Nat.card ((quantizer p).reached (full I)) = ∏ i, (p i).count ∧
    ∀ (S : Type) (m : Code I S), m.Correct (full I) p → (m.reached (full I)).Finite →
      ∏ i, (p i).count ≤ Nat.card (m.reached (full I)) :=
  (optimal p).2.2 (full I) (fun i => (p i).alphabet_subset) (fun _ => Set.Subset.rfl)

theorem finite_optimum :
    (quantizer p).Correct (tests p) p ∧
    Nat.card ((quantizer p).reached (tests p)) = ∏ i, (p i).count ∧
    ∀ (S : Type) (m : Code I S), m.Correct (tests p) p → (m.reached (tests p)).Finite →
      ∏ i, (p i).count ≤ Nat.card (m.reached (tests p)) :=
  (optimal p).2.2 (tests p) (fun _ => Set.Subset.rfl) (fun i => (p i).alphabet_subset)

end
end SSM.Async

#print axioms SSM.Async.optimal
#print axioms SSM.Async.interval_optimum
#print axioms SSM.Async.finite_optimum
