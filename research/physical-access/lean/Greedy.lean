import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Greedy covering by translates of a fixed finite set.

The incidence identity is exact. Each greedy step covers at least the
average number of still-uncovered points. After k steps the remaining
cardinality v satisfies (t + k) * v ≤ t * u for initial cardinality u.
Thus t steps suffice to halve it. Repeating m times covers the entire
group as soon as its cardinality is strictly less than 2^m.
-/

noncomputable section
open scoped Classical

namespace E82.Greedy

variable {G : Type} [AddGroup G]

def hits (F U : Finset G) (d : G) : Finset G :=
  U.filter fun x => x - d ∈ F

/-- The shifts D cover all of U except possibly the residual set V. -/
def CoversExcept (F U D V : Finset G) : Prop :=
  ∀ x ∈ U, x ∈ V ∨ ∃ d ∈ D, x - d ∈ F

variable [Fintype G]

/-- Each x in U is hit by exactly |F| shifts, via d ↦ x - d. -/
theorem incidence (F U : Finset G) :
    ∑ d : G, (hits F U d).card = U.card * F.card := by
  have row (x : G) : (∑ d : G, if x - d ∈ F then (1 : ℕ) else 0) = F.card := by
    calc
      _ = ∑ y : G, if y ∈ F then (1 : ℕ) else 0 :=
        (Equiv.subLeft x).sum_comp (fun y => if y ∈ F then (1 : ℕ) else 0)
      _ = F.card := by simp [Finset.sum_boole, Finset.filter_mem_eq_inter]
  calc
    _ = ∑ d : G, ∑ x ∈ U, if x - d ∈ F then (1 : ℕ) else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, hits]
    _ = U.card * F.card := by
      rw [Finset.sum_comm]
      exact Finset.sum_const_nat (fun x _ => row x)

variable {F : Finset G} {t : ℕ}

/-- Taking a maximum gives a shift with at least the average coverage.
The hypothesis implies positivity of both t and |F|. -/
theorem greedy_step (cost : Fintype.card G ≤ t * F.card) (U : Finset G) :
    ∃ d, U.card ≤ t * (hits F U d).card := by
  obtain ⟨d, _, best⟩ := Finset.univ.exists_max_image
    (fun j => (hits F U j).card) Finset.univ_nonempty
  refine ⟨d, Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le Fintype.card_pos cost))⟩
  calc
    U.card * F.card = ∑ j : G, (hits F U j).card := (incidence F U).symm
    _ ≤ ∑ _ : G, (hits F U d).card := Finset.sum_le_sum best
    _ = Fintype.card G * (hits F U d).card := by rw [Finset.sum_const_nat (by intros; rfl),
        Finset.card_univ]
    _ ≤ t * F.card * (hits F U d).card := Nat.mul_le_mul_right _ cost
    _ = t * (hits F U d).card * F.card := Nat.mul_right_comm _ _ _

/-- Integer-only bound for k successive greedy choices. -/
theorem greedy_round (cost : Fintype.card G ≤ t * F.card) (U : Finset G) (k : ℕ) :
    ∃ D V : Finset G, D.card ≤ k ∧ CoversExcept F U D V ∧
      (t + k) * V.card ≤ t * U.card := by
  induction k with
  | zero =>
    exact ⟨∅, U, le_refl 0, fun _ hx => Or.inl hx, le_refl _⟩
  | succ k ih =>
    obtain ⟨D, V, hd, cov, bound⟩ := ih
    obtain ⟨d, step⟩ := greedy_step cost V
    let W := V \ hits F V d
    have split : W.card + (hits F V d).card = V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    refine ⟨insert d D, W, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hd), ?_, ?_⟩
    · intro x hx
      rcases cov x hx with hv | ⟨e, he, hx'⟩
      · by_cases hh : x ∈ hits F V d
        · exact Or.inr ⟨d, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hh).2⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hh⟩)
      · exact Or.inr ⟨e, Finset.mem_insert_of_mem he, hx'⟩
    · have gain : W.card ≤ (t + k) * (hits F V d).card :=
        (Finset.card_le_card (show W ⊆ V from Finset.sdiff_subset)).trans
          (step.trans (Nat.mul_le_mul_right _ (Nat.le_add_right t k)))
      calc
        (t + k.succ) * W.card = (t + k) * W.card + W.card := Nat.succ_mul _ _
        _ ≤ (t + k) * W.card + (t + k) * (hits F V d).card := Nat.add_le_add_left gain _
        _ = (t + k) * V.card := by rw [← Nat.mul_add, split]
        _ ≤ t * U.card := bound

/-- Repeat rounds of t steps. The residual bound is free of rounding. -/
theorem repeated_halving (cost : Fintype.card G ≤ t * F.card) (U : Finset G) (m : ℕ) :
    ∃ D V : Finset G, D.card ≤ t * m ∧ CoversExcept F U D V ∧
      2 ^ m * V.card ≤ U.card := by
  induction m with
  | zero =>
    refine ⟨∅, U, Nat.zero_le _, fun _ hx => Or.inl hx, ?_⟩
    rw [Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
    obtain ⟨D, V, hd, cov, bound⟩ := ih
    obtain ⟨E, W, he, cov', shrink⟩ := greedy_round cost V t
    have ht : 0 < t := Nat.pos_of_mul_pos_right (lt_of_lt_of_le Fintype.card_pos cost)
    have half : 2 * W.card ≤ V.card := by
      apply Nat.le_of_mul_le_mul_left _ ht
      rw [← Nat.mul_assoc, Nat.mul_two]
      exact shrink
    refine ⟨D ∪ E, W, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (Finset.card_union_le D E).trans (Nat.add_le_add hd he)
    · intro x hx
      rcases cov x hx with hv | ⟨d, hd', hit⟩
      · rcases cov' x hv with hw | ⟨e, he', hit⟩
        · exact Or.inl hw
        · exact Or.inr ⟨e, Finset.mem_union_right _ he', hit⟩
      · exact Or.inr ⟨d, Finset.mem_union_left _ hd', hit⟩
    · rw [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ half).trans bound

/-- At most t*m translates suffice. No commutativity is needed. -/
theorem greedy_cover (F : Finset G) (t m : ℕ) (cost : Fintype.card G ≤ t * F.card)
    (bound : Fintype.card G < 2 ^ m) :
    ∃ shifts : Finset G, shifts.card ≤ t * m ∧ ∀ x : G, ∃ d ∈ shifts, x - d ∈ F := by
  obtain ⟨D, V, hd, cov, rem⟩ := repeated_halving cost Finset.univ m
  rw [Finset.card_univ] at rem
  refine ⟨D, hd, ?_⟩
  intro x
  rcases cov x (Finset.mem_univ x) with hv | hit
  · have pos : 1 ≤ V.card := Finset.card_pos.mpr ⟨x, hv⟩
    have low := Nat.mul_le_mul_left (2 ^ m) pos
    rw [Nat.mul_one] at low
    exact False.elim ((Nat.not_le_of_gt bound) (low.trans rem))
  · exact hit

end E82.Greedy

#print axioms E82.Greedy.incidence
#print axioms E82.Greedy.greedy_step
#print axioms E82.Greedy.greedy_round
#print axioms E82.Greedy.repeated_halving
#print axioms E82.Greedy.greedy_cover
