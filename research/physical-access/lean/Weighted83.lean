import Product
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Finite weighted schedule covers. Weights are arbitrary nonnegative reals.
They need not be rational or normalized. Repeated greedy halving uses
a positive integer budget t and the finite count of actual path tuples.
-/

noncomputable section
open scoped Classical

namespace E83.Weighted
open Finset E82.Product

variable {I J : Type} [Fintype I] {ρ : ℝ} {t : ℕ}

/-- A mixed plan whose worst covered mass is at least ρ times the total.
Dividing by the positive total converts it to a probability distribution. -/
def Guarantee (hit : I → J → Prop) (ρ : ℝ) : Prop :=
  ∃ w : I → ℝ, (∀ p, 0 ≤ w p) ∧ 0 < ∑ p, w p ∧
    ∀ x, ρ * (∑ p, w p) ≤ ∑ p, if hit p x then w p else 0

/-- The product distribution covers each tuple with mass at least ρ^K. -/
theorem tensor {hit : I → J → Prop} (h : Guarantee hit ρ) (hr : 0 ≤ ρ) (K : ℕ) :
    Guarantee (fun (p : Fin K → I) (x : Fin K → J) => ∀ i, hit (p i) (x i)) (ρ ^ K) := by
  obtain ⟨w, hw, mass, covered⟩ := h
  have total : (∑ p : Fin K → I, ∏ i, w (p i)) = (∑ j, w j)^K := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin K) (j : I) => w j)).symm
  refine ⟨fun p => ∏ i, w (p i), fun p => prod_nonneg (fun i _ => hw _), ?_, ?_⟩
  · rw [total]
    exact pow_pos mass K
  intro x
  rw [total, ← mul_pow]
  calc
    _ = ∏ _i : Fin K, ρ * (∑ p, w p) := by rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin K, ∑ p, if hit p (x i) then w p else 0 :=
        prod_le_prod (fun _ _ => mul_nonneg hr mass.le) (fun i _ => covered (x i))
    _ = ∑ p : Fin K → I, ∏ i, if hit (p i) (x i) then w (p i) else 0 :=
        Fintype.prod_sum (fun (i : Fin K) (p : I) => if hit p (x i) then w p else 0)
    _ = _ := by
      refine sum_congr rfl fun p _ => ?_
      rw [prod_ite_zero]
      simp

/-- Averaging gives an integer greedy progress inequality for every residual U. -/
theorem step [Nonempty I] {hit : I → J → Prop}
    (h : Guarantee hit ρ) (cost : 1 ≤ (t : ℝ) * ρ) (U : Finset J) :
    ∃ d, U.card ≤ t * (hits (fun x => univ.filter fun j => hit j x) U d).card := by
  obtain ⟨w, hw, mass, covered⟩ := h
  let N := fun x => univ.filter fun j => hit j x
  obtain ⟨d, _, best⟩ := univ.exists_max_image (fun j => (hits N U j).card) univ_nonempty
  have double : (∑ x ∈ U, ∑ p, if hit p x then w p else 0) =
      ∑ p, w p * ((hits N U p).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp [hits, N, ← sum_filter, mul_comm]
  have upper : (∑ p, w p * ((hits N U p).card : ℝ)) ≤
      (∑ p, w p) * ((hits N U d).card : ℝ) := by
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best p hp)) (hw p)
  refine ⟨d, ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ mass
  calc
    _ = (1 : ℝ) * ((∑ p, w p) * U.card) := (one_mul _).symm
    _ ≤ ((t : ℝ) * ρ) * ((∑ p, w p) * U.card) :=
      mul_le_mul_of_nonneg_right cost (mul_nonneg mass.le (Nat.cast_nonneg _))
    _ = (t : ℝ) * (∑ _x ∈ U, ρ * (∑ p, w p)) := by
      rw [sum_const, nsmul_eq_mul]; ac_rfl
    _ ≤ (t : ℝ) * (∑ x ∈ U, ∑ p, if hit p x then w p else 0) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => covered x) (Nat.cast_nonneg _)
    _ ≤ (t : ℝ) * ((∑ p, w p) * ((hits N U d).card : ℝ)) := by
      rw [double]
      exact mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)
    _ = _ := mul_left_comm _ _ _

variable {N : J → Finset I}

omit [Fintype I] in
/-- The integer part of the greedy argument only uses the progress bound. -/
theorem round_bound (advance : ∀ U : Finset J, ∃ p, U.card ≤ t * (hits N U p).card)
    (U : Finset J) (k : ℕ) :
    ∃ D V, D.card ≤ k ∧ CoversExcept N U D V ∧ (t + k) * V.card ≤ t * U.card := by
  induction k with
  | zero =>
    exact ⟨∅, U, le_refl 0, fun _ hx => Or.inl hx, le_refl _⟩
  | succ k ih =>
    obtain ⟨D, V, hd, cov, bound⟩ := ih
    obtain ⟨p, gain⟩ := advance V
    let W := V \ hits N V p
    have split : W.card + (hits N V p).card = V.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    refine ⟨insert p D, W, (card_insert_le _ _).trans (Nat.succ_le_succ hd), ?_, ?_⟩
    · intro x hx
      rcases cov x hx with hv | ⟨e, he, hx'⟩
      · by_cases hh : x ∈ hits N V p
        · exact Or.inr ⟨p, mem_insert_self _ _, (mem_filter.mp hh).2⟩
        · exact Or.inl (mem_sdiff.mpr ⟨hv, hh⟩)
      · exact Or.inr ⟨e, mem_insert_of_mem he, hx'⟩
    · have hw : W.card ≤ (t + k) * (hits N V p).card :=
        (card_le_card (show W ⊆ V from sdiff_subset)).trans
          (gain.trans (Nat.mul_le_mul_right _ (Nat.le_add_right t k)))
      calc
        (t + k.succ) * W.card = (t + k) * W.card + W.card := Nat.succ_mul _ _
        _ ≤ (t + k) * W.card + (t + k) * (hits N V p).card := Nat.add_le_add_left hw _
        _ = (t + k) * V.card := by rw [← Nat.mul_add, split]
        _ ≤ t * U.card := bound

omit [Fintype I] in
theorem rounds (advance : ∀ U : Finset J, ∃ p, U.card ≤ t * (hits N U p).card)
    (ht : 0 < t) (U : Finset J) (m : ℕ) :
    ∃ D V, D.card ≤ t * m ∧ CoversExcept N U D V ∧ 2^m * V.card ≤ U.card := by
  induction m with
  | zero =>
    refine ⟨∅, U, Nat.zero_le _, fun _ hx => Or.inl hx, ?_⟩
    rw [Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
    obtain ⟨D, V, hd, cov, rem⟩ := ih
    obtain ⟨E, W, he, cov', shrink⟩ := round_bound advance V t
    have half : 2 * W.card ≤ V.card := by
      apply Nat.le_of_mul_le_mul_left _ ht
      rw [← Nat.mul_assoc, Nat.mul_two]
      exact shrink
    refine ⟨D ∪ E, W, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le D E).trans (Nat.add_le_add hd he)
    · intro x hx
      rcases cov x hx with hv | ⟨d, hd', hit⟩
      · rcases cov' x hv with hw | ⟨e, he', hit⟩
        · exact Or.inl hw
        · exact Or.inr ⟨e, mem_union_right _ he', hit⟩
      · exact Or.inr ⟨d, mem_union_left _ hd', hit⟩
    · rw [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ half).trans rem

/-- A deterministic public schedule book covering all allowed path tuples. -/
theorem plan_book [Fintype J] [Nonempty I] {hit : I → J → Prop}
    (h : Guarantee hit ρ) (hr : 0 ≤ ρ) (K t m : ℕ) (ht : 0 < t)
    (cost : 1 ≤ (t : ℝ) * ρ ^ K) (bound : Fintype.card J ^ K < 2^m) :
    ∃ D : Finset (Fin K → I), D.card ≤ t*m ∧
      ∀ x : Fin K → J, ∃ p ∈ D, ∀ i, hit (p i) (x i) := by
  obtain ⟨D, V, hd, cov, rem⟩ := rounds (step (tensor h hr K) cost) ht univ m
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at rem
  refine ⟨D, hd, fun x => ?_⟩
  rcases cov x (mem_univ _) with hx | ⟨p, hp, hx⟩
  · have pos : 1 ≤ V.card := card_pos.mpr ⟨x, hx⟩
    have low := Nat.mul_le_mul_left (2 ^ m) pos
    rw [Nat.mul_one] at low
    exact False.elim ((Nat.not_le_of_gt bound) (low.trans rem))
  · exact ⟨p, hp, ((@mem_filter _ (fun a : Fin K → I => ∀ i, hit (a i) (x i))
      (fun _ => Classical.propDecidable _) _ _).mp hx).2⟩

end E83.Weighted

#print axioms E83.Weighted.tensor
#print axioms E83.Weighted.step
#print axioms E83.Weighted.round_bound
#print axioms E83.Weighted.rounds
#print axioms E83.Weighted.plan_book
