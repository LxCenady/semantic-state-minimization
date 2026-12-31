import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Count successes of a fixed label with a fixed page-read schedule R.
Each page assignment x : P → Y is possible. A query selects nonempty
T and requests the sum of its pages in the finite additive group Y.
Public query and label dependence may be hardwired into both functions.
Encoders use only the pages in R. Decoders see only the message.
This bound counts successful inputs over the full product even if a
particular label will be assigned to only a subset of those inputs.
-/

noncomputable section
open scoped Classical

namespace E82.SumLower

variable {P Y M : Type} [AddCommGroup Y]

def ReadsOnly (R : Finset P) (enc : (P → Y) → M) : Prop :=
  ∀ x y, (∀ k ∈ R, x k = y k) → enc x = enc y

/-- Knowing the sum and all but one selected page determines that page. -/
theorem recover_page (T : Finset P) (j : P) (hj : j ∈ T) (x y : P → Y)
    (other : ∀ k, k ≠ j → x k = y k) (same : ∑ k ∈ T, x k = ∑ k ∈ T, y k) :
    x = y := by
  have rest : ∑ k ∈ T.erase j, x k = ∑ k ∈ T.erase j, y k :=
    Finset.sum_congr rfl fun k hk => other k (Finset.mem_erase.mp hk).1
  rw [← Finset.add_sum_erase T x hj, ← Finset.add_sum_erase T y hj, rest] at same
  funext k
  by_cases hk : k = j
  · subst k
    exact add_right_cancel same
  · exact other k hk

variable [Fintype P] [Fintype Y]

def success (T : Finset P) (guess : (P → Y) → Y) : Finset (P → Y) :=
  Finset.univ.filter fun x => guess x = ∑ k ∈ T, x k

/-- Replace page j in a successful input by a free symbol z. The code
and other page values determine its guess, hence the missing page.
The modified input and code thus retain the input and z injectively. -/
theorem injection_bound {C : Type} [Fintype C] (T : Finset P) (j : P) (hj : j ∈ T)
    (guess : (P → Y) → Y) (code : (P → Y) → C)
    (det : ∀ x y, code x = code y → (∀ k, k ≠ j → x k = y k) → guess x = guess y) :
    (success T guess).card * Fintype.card Y ≤
      Fintype.card C * Fintype.card Y ^ Fintype.card P := by
  let pack := fun p : ↥(success T guess) × Y =>
    (code p.1.val, Function.update p.1.val j p.2)
  have inj : Function.Injective pack := by
    rintro ⟨x, z⟩ ⟨y, w⟩ eq
    have hc : code x.val = code y.val := congrArg Prod.fst eq
    have hu : Function.update x.val j z = Function.update y.val j w := congrArg Prod.snd eq
    have other (k : P) (hk : k ≠ j) : x.val k = y.val k := by
      have atK := congrFun hu k
      rw [Function.update_of_ne hk, Function.update_of_ne hk] at atK
      exact atK
    apply Prod.ext
    · apply Subtype.ext
      apply recover_page T j hj _ _ other
      have hx := (Finset.mem_filter.mp x.property).2
      have hy := (Finset.mem_filter.mp y.property).2
      exact hx.symm.trans ((det _ _ hc other).trans hy)
    · have atJ := congrFun hu j
      rw [Function.update_self, Function.update_self] at atJ
      exact atJ
  have card := Fintype.card_le_of_injective pack inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] at card
  exact card

/-- With a covered selector, retain the message. With any selected
page unread, the other pages alone already determine the guess. -/
theorem selector_bound [Fintype M] (T R : Finset P) (nonempty : T.Nonempty)
    (enc : (P → Y) → M) (dec : M → Y) (reads : ReadsOnly R enc) :
    (success T (fun x => dec (enc x))).card * Fintype.card Y ≤
      (if T ⊆ R then Fintype.card M else 1) * Fintype.card Y ^ Fintype.card P := by
  by_cases hit : T ⊆ R
  · rw [if_pos hit]
    obtain ⟨j, hj⟩ := nonempty
    exact injection_bound T j hj _ enc fun _ _ eq _ => congrArg dec eq
  · rw [if_neg hit, ← Fintype.card_unit]
    obtain ⟨j, hj, unread⟩ := Finset.not_subset.mp hit
    apply injection_bound T j hj _ (fun _ => ())
    intro x y _ other
    exact congrArg dec (reads x y fun k hk => other k (fun e => unread (e ▸ hk)))

variable {I : Type} [Fintype I]

/-- Repeated selectors are counted separately via their indices. -/
def successPairs (T : I → Finset P) (guess : I → (P → Y) → Y) :
    Finset (I × (P → Y)) :=
  Finset.univ.filter fun p => guess p.1 p.2 = ∑ k ∈ T p.1, p.2 k

theorem count_pairs (T : I → Finset P) (guess : I → (P → Y) → Y) :
    (successPairs T guess).card = ∑ i, (success (T i) (guess i)).card := by
  calc
    _ = ∑ p : I × (P → Y), if guess p.1 p.2 = ∑ k ∈ T p.1, p.2 k then (1 : ℕ) else 0 := by
      simp only [successPairs, Finset.sum_boole, Nat.cast_id]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [success, Finset.sum_boole, Nat.cast_id]

omit [Fintype P] in
theorem count_weights (T : I → Finset P) (R : Finset P) (m d : ℕ)
    (cap : (Finset.univ.filter fun i => T i ⊆ R).card ≤ d) :
    (∑ i, if T i ⊆ R then m else 1) ≤ Fintype.card I + (m - 1) * d := by
  calc
    _ ≤ ∑ i, (1 + (m - 1) * (if T i ⊆ R then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hit : T i ⊆ R
      · rw [if_pos hit, if_pos hit, Nat.mul_one]
        omega
      · rw [if_neg hit, if_neg hit, Nat.mul_zero, Nat.add_zero]
    _ = Fintype.card I + (m - 1) * (Finset.univ.filter fun i => T i ⊆ R).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _

/-- For one fixed read schedule at most d selector indices can benefit
from an increased message alphabet. The encoder and decoder may depend
on the public index, including for repeated selectors. -/
theorem total_bound [Fintype M] (T : I → Finset P) (R : Finset P) (d : ℕ)
    (nonempty : ∀ i, (T i).Nonempty)
    (enc : I → (P → Y) → M) (dec : I → M → Y) (reads : ∀ i, ReadsOnly R (enc i))
    (cap : (Finset.univ.filter fun i => T i ⊆ R).card ≤ d) :
    (successPairs T (fun i x => dec i (enc i x))).card * Fintype.card Y ≤
      (Fintype.card I + (Fintype.card M - 1) * d) * Fintype.card Y ^ Fintype.card P := by
  rw [count_pairs, Finset.sum_mul]
  calc
    _ ≤ ∑ i, (if T i ⊆ R then Fintype.card M else 1) * Fintype.card Y ^ Fintype.card P :=
      Finset.sum_le_sum fun i _ => selector_bound (T i) R (nonempty i) (enc i) (dec i) (reads i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (count_weights T R _ d cap)

end E82.SumLower

#print axioms E82.SumLower.recover_page
#print axioms E82.SumLower.injection_bound
#print axioms E82.SumLower.selector_bound
#print axioms E82.SumLower.count_pairs
#print axioms E82.SumLower.count_weights
#print axioms E82.SumLower.total_bound
