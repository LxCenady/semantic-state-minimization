import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A finite incidence construction for simulating a read with a fixed plan.
A simulated probe may return the correct message or miss. On a miss, a
preselected fallback symbol is sent. Rows count labelled choices, including
distinct indices that happen to have identical success sets. Computing the
reply does not require the original message, the target or row membership.
The plan's read restrictions must be witnessed by the supplied probe.
-/

noncomputable section
open scoped Classical

namespace E82.BlindUpper
open Finset

variable {X I M L : Type}

def reply (probe : I → X → Option M) (p : I) (g : M) (x : X) : M :=
  (probe p x).getD g

/-- The region on which this plan and fallback reproduce the old message. -/
def success (A : Finset X) (f : X → M) (probe : I → X → Option M)
    (u : I × M) : Finset X :=
  A.filter fun x => reply probe u.1 u.2 x = f x

/-- One new row for each old label, plan and fixed fallback symbol. -/
def row (A : L → Finset X) (f : L → X → M) (probe : L → I → X → Option M)
    (j : L × I × M) : Finset X :=
  success (A j.1) (f j.1) (probe j.1) j.2

theorem mem_row (A : L → Finset X) (f : L → X → M) (probe : L → I → X → Option M)
    (j : L × I × M) (x : X) :
    x ∈ row A f probe j ↔ x ∈ A j.1 ∧ reply (probe j.1) j.2.1 j.2.2 x = f j.1 x :=
  mem_filter

/-- On every new row the original decoder still produces the desired answer.
No decoding or test of membership in the row is needed on the sender side. -/
theorem row_correct {Y : Type} {A : L → Finset X} {f : L → X → M}
    {probe : L → I → X → Option M} (decode : L → M → Y) (target : X → Y)
    (ok : ∀ l, ∀ x ∈ A l, decode l (f l x) = target x)
    (j : L × I × M) {x : X} (hx : x ∈ row A f probe j) :
    decode j.1 (reply (probe j.1) j.2.1 j.2.2 x) = target x := by
  obtain ⟨hA, hs⟩ := (mem_row _ _ _ _ _).mp hx
  rw [hs]
  exact ok _ _ hA

variable [Fintype I] [Fintype M]

theorem card_filter_pairs (P : I × M → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ p, (univ.filter fun g => P (p, g)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- Every fallback works after a hit. Exactly one works after a miss. -/
theorem fallback_count (v : Option M) (m : M) (safe : v = some m ∨ v = none) :
    (univ.filter fun g => v.getD g = m).card =
      1 + (Fintype.card M - 1) * (if v = some m then 1 else 0) := by
  rcases safe with rfl | rfl
  · have := Fintype.card_pos_iff.mpr (show Nonempty M from ⟨m⟩)
    simp
    omega
  · simp
    refine card_eq_one.mpr ⟨m, ?_⟩
    ext g
    simp

/-- Exact one-label incidence count, using the actual number of hits on x. -/
theorem success_count {A : Finset X} (f : X → M) (probe : I → X → Option M)
    {x : X} (hx : x ∈ A) (safe : ∀ p, probe p x = some (f x) ∨ probe p x = none) :
    (univ.filter fun u => x ∈ success A f probe u).card =
      Fintype.card I + (Fintype.card M - 1) *
        (univ.filter fun p => probe p x = some (f x)).card := by
  rw [card_filter_pairs]
  calc
    _ = ∑ p, (1 + (Fintype.card M - 1) *
        (if probe p x = some (f x) then 1 else 0)) := by
      refine sum_congr rfl fun p _ => ?_
      simpa only [success, mem_filter, hx, true_and, reply] using
        fallback_count (probe p x) (f x) (safe p)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← card_filter]
      simp

theorem success_freq {A : Finset X} (f : X → M) (probe : I → X → Option M)
    {x : X} (hx : x ∈ A) (safe : ∀ p, probe p x = some (f x) ∨ probe p x = none)
    {a : ℕ} (hits : a ≤ (univ.filter fun p => probe p x = some (f x)).card) :
    Fintype.card I + (Fintype.card M - 1) * a ≤
      (univ.filter fun u => x ∈ success A f probe u).card := by
  rw [success_count f probe hx safe]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hits) _

variable [Fintype L]

/-- Count the new rows serving each history. The hypotheses on simulations
and hits need hold only inside the old label's own success set. -/
theorem row_freq (A : L → Finset X) (f : L → X → M) (probe : L → I → X → Option M)
    (a c : ℕ)
    (old : ∀ x, c ≤ (univ.filter fun l => x ∈ A l).card)
    (safe : ∀ l, ∀ x ∈ A l, ∀ p, probe l p x = some (f l x) ∨ probe l p x = none)
    (hits : ∀ l, ∀ x ∈ A l, a ≤ (univ.filter fun p => probe l p x = some (f l x)).card)
    (x : X) :
    c * (Fintype.card I + (Fintype.card M - 1) * a) ≤
      (univ.filter fun j => x ∈ row A f probe j).card := by
  rw [card_filter_pairs]
  let active := univ.filter fun l => x ∈ A l
  let mult := Fintype.card I + (Fintype.card M - 1) * a
  calc
    _ ≤ active.card * mult := Nat.mul_le_mul_right _ (old x)
    _ = ∑ _ ∈ active, mult := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ l ∈ active, (univ.filter fun u => x ∈ row A f probe (l, u)).card := by
      refine sum_le_sum fun l hl => ?_
      have hx : x ∈ A l := (mem_filter.mp hl).2
      exact success_freq (f l) (probe l) hx (safe l x hx) (hits l x hx)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end E82.BlindUpper

#print axioms E82.BlindUpper.mem_row
#print axioms E82.BlindUpper.row_correct
#print axioms E82.BlindUpper.card_filter_pairs
#print axioms E82.BlindUpper.fallback_count
#print axioms E82.BlindUpper.success_count
#print axioms E82.BlindUpper.success_freq
#print axioms E82.BlindUpper.row_freq
