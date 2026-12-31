import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Finite product bounds from two one-instance incidence certificates.

A legal label chooses an edge independently in each coordinate. A
label covers exactly the product of its chosen edges. The selected set
of labels can be arbitrary. Indexing rows and columns by finite types
retains their multiplicities even if table entries coincide. All
estimates use integer arithmetic, including K = 0.
-/

noncomputable section
open scoped Classical

namespace E82.Product

section Greedy

variable {Y I : Type}

def hits (N : Y → Finset I) (U : Finset Y) (d : I) : Finset Y :=
  U.filter fun x => d ∈ N x

def CoversExcept (N : Y → Finset I) (U : Finset Y) (D : Finset I) (V : Finset Y) : Prop :=
  ∀ x ∈ U, x ∈ V ∨ ∃ d ∈ D, d ∈ N x

variable [Fintype I]

/-- Count incidences between uncovered points and all row indices. -/
theorem incidence (N : Y → Finset I) (U : Finset Y) :
    ∑ d : I, (hits N U d).card = ∑ x ∈ U, (N x).card := by
  calc
    _ = ∑ d : I, ∑ x ∈ U, if d ∈ N x then (1 : ℕ) else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, hits]
    _ = ∑ x ∈ U, (N x).card := by
      rw [Finset.sum_comm]
      simp [Finset.sum_boole, Finset.filter_mem_eq_inter]

variable [Nonempty I] {N : Y → Finset I} {a t : ℕ}

theorem greedy_step (degree : ∀ x, a ≤ (N x).card) (cost : Fintype.card I ≤ t * a)
    (U : Finset Y) : ∃ d, U.card ≤ t * (hits N U d).card := by
  obtain ⟨d, _, best⟩ := Finset.univ.exists_max_image
    (fun j => (hits N U j).card) Finset.univ_nonempty
  refine ⟨d, Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le Fintype.card_pos cost))⟩
  calc
    U.card * a = ∑ _ ∈ U, a := (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ x ∈ U, (N x).card := Finset.sum_le_sum fun x _ => degree x
    _ = ∑ j : I, (hits N U j).card := (incidence N U).symm
    _ ≤ ∑ _ : I, (hits N U d).card := Finset.sum_le_sum best
    _ = Fintype.card I * (hits N U d).card := by
      rw [Finset.sum_const_nat (by intros; rfl), Finset.card_univ]
    _ ≤ t * a * (hits N U d).card := Nat.mul_le_mul_right _ cost
    _ = t * (hits N U d).card * a := Nat.mul_right_comm _ _ _

/-- Integer-only bound for k successive greedy choices. -/
theorem greedy_round (degree : ∀ x, a ≤ (N x).card) (cost : Fintype.card I ≤ t * a)
    (U : Finset Y) (k : ℕ) :
    ∃ (D : Finset I) (V : Finset Y), D.card ≤ k ∧ CoversExcept N U D V ∧
      (t + k) * V.card ≤ t * U.card := by
  induction k with
  | zero =>
    exact ⟨∅, U, le_refl 0, fun _ hx => Or.inl hx, le_refl _⟩
  | succ k ih =>
    obtain ⟨D, V, hd, cov, bound⟩ := ih
    obtain ⟨d, step⟩ := greedy_step degree cost V
    let W := V \ hits N V d
    have split : W.card + (hits N V d).card = V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    refine ⟨insert d D, W, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hd), ?_, ?_⟩
    · intro x hx
      rcases cov x hx with hv | ⟨e, he, hx'⟩
      · by_cases hh : x ∈ hits N V d
        · exact Or.inr ⟨d, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hh).2⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hv, hh⟩)
      · exact Or.inr ⟨e, Finset.mem_insert_of_mem he, hx'⟩
    · have gain : W.card ≤ (t + k) * (hits N V d).card :=
        (Finset.card_le_card (show W ⊆ V from Finset.sdiff_subset)).trans
          (step.trans (Nat.mul_le_mul_right _ (Nat.le_add_right t k)))
      calc
        (t + k.succ) * W.card = (t + k) * W.card + W.card := Nat.succ_mul _ _
        _ ≤ (t + k) * W.card + (t + k) * (hits N V d).card := Nat.add_le_add_left gain _
        _ = (t + k) * V.card := by rw [← Nat.mul_add, split]
        _ ≤ t * U.card := bound

/-- Repeat rounds of t steps. The residual bound is free of rounding. -/
theorem repeated_halving (degree : ∀ x, a ≤ (N x).card) (cost : Fintype.card I ≤ t * a)
    (U : Finset Y) (m : ℕ) :
    ∃ (D : Finset I) (V : Finset Y), D.card ≤ t * m ∧ CoversExcept N U D V ∧
      2 ^ m * V.card ≤ U.card := by
  induction m with
  | zero =>
    refine ⟨∅, U, Nat.zero_le _, fun _ hx => Or.inl hx, ?_⟩
    rw [Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
    obtain ⟨D, V, hd, cov, bound⟩ := ih
    obtain ⟨E, W, he, cov', shrink⟩ := greedy_round degree cost V t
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

/-- A greedy cover for arbitrary finite incidence tables. -/
theorem greedy_cover [Fintype Y] (degree : ∀ x, a ≤ (N x).card)
    (cost : Fintype.card I ≤ t * a) {m : ℕ} (bound : Fintype.card Y < 2 ^ m) :
    ∃ D : Finset I, D.card ≤ t * m ∧ ∀ x : Y, ∃ d ∈ D, d ∈ N x := by
  obtain ⟨D, V, hd, cov, rem⟩ := repeated_halving degree cost Finset.univ m
  rw [Finset.card_univ] at rem
  refine ⟨D, hd, ?_⟩
  intro x
  rcases cov x (Finset.mem_univ x) with hv | hit
  · have pos : 1 ≤ V.card := Finset.card_pos.mpr ⟨x, hv⟩
    have low := Nat.mul_le_mul_left (2 ^ m) pos
    rw [Nat.mul_one] at low
    exact False.elim ((Nat.not_le_of_gt bound) (low.trans rem))
  · exact hit

end Greedy

variable {X : Type}

/-- One legal edge per coordinate, with no restriction on repeated edges. -/
abbrev Label (E : Finset (Finset X)) (K : ℕ) := Fin K → ↥E

def Covers {E : Finset (Finset X)} {K : ℕ} (L : Finset (Label E K)) : Prop :=
  ∀ x : Fin K → X, ∃ s ∈ L, ∀ i, x i ∈ (s i).val

/-- One-instance row multiplicities tensorize. Greedy selection takes
place among index tuples before identical labels are deduplicated. -/
theorem row_upper [Fintype X] {I : Type} [Fintype I] [Nonempty I]
    (E : Finset (Finset X)) (K : ℕ) (row : I → Finset X) (a t m : ℕ)
    (legal : ∀ j, row j ∈ E)
    (freq : ∀ x : X, a ≤ (Finset.univ.filter fun j => x ∈ row j).card)
    (cost : Fintype.card I ^ K ≤ t * a ^ K)
    (bound : Fintype.card X ^ K < 2 ^ m) :
    ∃ L : Finset (Label E K), L.card ≤ t * m ∧ Covers L := by
  let rows := fun x : X => Finset.univ.filter fun j => x ∈ row j
  let N := fun x : Fin K → X => Fintype.piFinset (fun i => rows (x i))
  have degree (x : Fin K → X) : a ^ K ≤ (N x).card := by
    dsimp only [N]
    rw [Fintype.card_piFinset]
    calc
      a ^ K = ∏ _ : Fin K, a := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i, (rows (x i)).card :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => freq (x i))
  have cost' : Fintype.card (Fin K → I) ≤ t * a ^ K := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact cost
  have bound' : Fintype.card (Fin K → X) < 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact bound
  obtain ⟨D, size, cover⟩ := greedy_cover degree cost' bound'
  let toLabel := fun d : Fin K → I => fun i : Fin K => (⟨row (d i), legal (d i)⟩ : ↥E)
  refine ⟨D.image toLabel, Finset.card_image_le.trans size, ?_⟩
  intro x
  obtain ⟨d, hd, hit⟩ := cover x
  refine ⟨toLabel d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩
  intro i
  exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hit i)).2

/-- The column certificate bounds every cover, including labels not
obtained from any particular row table. Counting column indices
preserves multiplicities of repeated values. -/
theorem col_lower {J : Type} [Fintype J] (E : Finset (Finset X)) (K : ℕ)
    (col : J → X) (d : ℕ)
    (cap : ∀ e ∈ E, (Finset.univ.filter fun j => col j ∈ e).card ≤ d)
    (L : Finset (Label E K)) (cover : Covers L) :
    Fintype.card J ^ K ≤ L.card * d ^ K := by
  let cols := fun e : Finset X => Finset.univ.filter fun j => col j ∈ e
  let box := fun s : Label E K => Fintype.piFinset (fun i => cols (s i).val)
  have small (s : Label E K) : (box s).card ≤ d ^ K := by
    dsimp only [box]
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin K, d :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => cap _ (s i).property)
      _ = d ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have sub : Finset.univ ⊆ L.biUnion box := by
    intro y _
    obtain ⟨s, hs, hitsAll⟩ := cover (fun i => col (y i))
    refine Finset.mem_biUnion.mpr ⟨s, hs, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hitsAll i⟩
  calc
    Fintype.card J ^ K = (Finset.univ : Finset (Fin K → J)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    _ ≤ (L.biUnion box).card := Finset.card_le_card sub
    _ ≤ ∑ s ∈ L, (box s).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ L, d ^ K := Finset.sum_le_sum fun s _ => small s
    _ = L.card * d ^ K := Finset.sum_const_nat fun _ _ => rfl

/-- The bounds hold simultaneously for an optimal cover of the product.
The row and column certificates need not be optimal or have equal value. -/
theorem certificate_bounds [Fintype X] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (E : Finset (Finset X)) (K : ℕ) (row : I → Finset X) (col : J → X) (a d t m : ℕ)
    (legal : ∀ j, row j ∈ E)
    (freq : ∀ x : X, a ≤ (Finset.univ.filter fun j => x ∈ row j).card)
    (cost : Fintype.card I ^ K ≤ t * a ^ K)
    (bound : Fintype.card X ^ K < 2 ^ m)
    (cap : ∀ e ∈ E, (Finset.univ.filter fun j => col j ∈ e).card ≤ d) :
    ∃ L : Finset (Label E K), Covers L ∧
      (∀ M : Finset (Label E K), Covers M → L.card ≤ M.card) ∧
      Fintype.card J ^ K ≤ L.card * d ^ K ∧ L.card ≤ t * m := by
  obtain ⟨U, hu, cov⟩ := row_upper E K row a t m legal freq cost bound
  let feasible := (Finset.univ : Finset (Finset (Label E K))).filter Covers
  have member (M : Finset (Label E K)) (h : Covers M) : M ∈ feasible :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨L, hl, best⟩ := feasible.exists_min_image Finset.card ⟨U, member U cov⟩
  have ok : Covers L := (Finset.mem_filter.mp hl).2
  exact ⟨L, ok, fun M h => best M (member M h), col_lower E K col d cap L ok,
    (best U (member U cov)).trans hu⟩

end E82.Product

#print axioms E82.Product.incidence
#print axioms E82.Product.greedy_step
#print axioms E82.Product.greedy_round
#print axioms E82.Product.repeated_halving
#print axioms E82.Product.greedy_cover
#print axioms E82.Product.row_upper
#print axioms E82.Product.col_lower
#print axioms E82.Product.certificate_bounds
