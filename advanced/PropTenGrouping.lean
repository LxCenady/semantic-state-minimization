import PropTenMeasure

/-! The horizontal obstruction. Each target receiving n sources can be
covered either by n source intervals or by its own rescaled interval. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open Finset
variable {S : Type}

def incoming (Q : Finset S) (f : S → S) (t : S) := (Q.filter fun s => f s = t).card

theorem group_sum (Q T : Finset S) (f : S → S) (maps : ∀ s ∈ Q, f s ∈ T) (g : S → ℝ) :
    ∑ s ∈ Q, g (f s) = ∑ t ∈ T, (incoming Q f t:ℝ) * g t := by
  rw [← sum_fiberwise_of_maps_to maps (fun s => g (f s))]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ _s ∈ Q.filter (fun s => f s = t), g t :=
      sum_congr rfl fun s h => congrArg g (mem_filter.mp h).2
    _ = _ := by simp [incoming]

theorem two_cover (Q T : Finset S) (x y : S → Segment)
    (cover : ∀ v ∈ Set.Ioo (0:ℝ) 1,
      (∃ s ∈ Q, (x s).has v) ∨ (∃ t ∈ T, (y t).has v)) :
    1 ≤ (∑ s ∈ Q, (x s).width) + (∑ t ∈ T, (y t).width) := by
  let family : (Q ⊕ T) → Segment := Sum.elim (fun s => x s.val) (fun t => y t.val)
  have h : ∀ v ∈ Set.Ioo (0:ℝ) 1, ∃ i ∈ (univ : Finset (Q ⊕ T)), (family i).has v := by
    intro v hv
    rcases cover v hv with ⟨s,hs,e⟩|⟨t,ht,e⟩
    · exact ⟨Sum.inl ⟨s,hs⟩,mem_univ _,e⟩
    · exact ⟨Sum.inr ⟨t,ht⟩,mem_univ _,e⟩
  have c := cover_length univ family one_pos h
  rw [Fintype.sum_sum_type] at c
  rw [sum_subtype Q (fun _ => Iff.rfl) (fun s => (x s).width),
      sum_subtype T (fun _ => Iff.rfl) (fun t => (y t).width)]
  exact c

theorem grouped_cover (Q T : Finset S) (f : S → S) (maps : ∀ s ∈ Q, f s ∈ T)
    (x y : S → Segment) (δ u : ℝ) (pos : 0 < δ) (k : ℕ) (hu : 0 < u) (lt : u < 1)
    (wx : ∀ s, (x s).width = δ) (wy : ∀ t, (y t).width = (k+u)*δ)
    (cover : ∀ v ∈ Set.Ioo (0:ℝ) 1, ∃ s ∈ Q, (x s).has v ∧ (y (f s)).has v) :
    1 ≤ δ * (u*Q.card + k*(1-u)*T.card) := by
  let n := incoming Q f
  have h : 1 ≤ (∑ s ∈ Q.filter (fun s => n (f s) ≤ k), (x s).width) +
      (∑ t ∈ T.filter (fun t => ¬n t ≤ k), (y t).width) := by
    apply two_cover
    intro v hv
    obtain ⟨s,hs,l,r⟩ := cover v hv
    by_cases e : n (f s) ≤ k
    · exact Or.inl ⟨s,mem_filter.mpr ⟨hs,e⟩,l⟩
    · exact Or.inr ⟨f s,mem_filter.mpr ⟨maps s hs,e⟩,r⟩
  simp only [wx,wy,sum_filter] at h
  rw [group_sum Q T f maps (fun t => if n t ≤ k then δ else 0),← sum_add_distrib] at h
  have total := group_sum Q T f maps (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at total
  calc
    _ ≤ _ := h
    _ ≤ ∑ t ∈ T, (δ*u*(n t:ℝ) + δ*k*(1-u)) := by
      refine sum_le_sum ?_
      intro t _
      change (n t:ℝ)*(if n t ≤ k then δ else 0) + _ ≤ _
      by_cases e : n t ≤ k
      · have ge : (0:ℝ) ≤ (k:ℝ) - n t := sub_nonneg.mpr (by exact_mod_cast e)
        simp only [if_pos e,if_neg (not_not.mpr e)]
        linarith [mul_nonneg (mul_nonneg pos.le (sub_nonneg.mpr lt.le)) ge]
      · have ge : (0:ℝ) ≤ (n t:ℝ) - (k+1) :=
          sub_nonneg.mpr (by exact_mod_cast Nat.lt_of_not_ge e)
        simp only [if_neg e,if_pos e]
        linarith [mul_nonneg (mul_nonneg pos.le hu.le) ge]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      unfold n
      rw [← total]
      ring

end
end SSM.Slice
#print axioms SSM.Slice.grouped_cover
