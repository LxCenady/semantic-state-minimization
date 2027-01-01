import E84Projection
import Mathlib.Data.Nat.Choose.Vandermonde

/-! A cut may split any one currently uncertain interval. Keep all preceding
cuts. This is independent of both the order of cuts and any choice of codec. -/
open Finset
namespace E84
def fac (xs : List ℕ) : ℕ := (xs.map Nat.factorial).prod

lemma fac_pos (xs : List ℕ) : 0 < fac xs := by
  induction xs with
  | nil => simp [fac]
  | cons x xs h =>
    change 0 < x.factorial * fac xs
    exact Nat.mul_pos x.factorial_pos h

inductive Refines : List ℕ → List ℕ → List ℕ → Prop
  | stop (xs : List ℕ) : Refines xs xs []
  | split (u v : List ℕ) (a b : ℕ) {last steps : List ℕ}
      (later : Refines (u ++ a :: b :: v) last steps) :
      Refines (u ++ (a+b) :: v) last ((a+b).choose a :: steps)

variable {A C D L M : List ℕ}

lemma Refines.facts (r : Refines A C L) :
    L.prod * fac C = fac A ∧ ∀ i ∈ L, 0 < i := by
  induction r with
  | stop xs => simp
  | split u v a b t ih =>
    constructor
    · rw [List.prod_cons, Nat.mul_assoc, ih.1]
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at h
      simp only [fac,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
      rw [← h]
      ring
    · exact List.forall_mem_cons.mpr ⟨Nat.choose_pos (Nat.le_add_right a b), ih.2⟩

/-- Joint ambiguity with known block sizes. Concrete histories have this same
cardinality even when arriving in a different order. -/
def extensions (A C : List ℕ) := fac A / fac C

theorem Refines.count (r : Refines A C L) : L.prod = extensions A C := by
  unfold extensions
  rw [← r.facts.1, Nat.mul_div_cancel _ (fac_pos _)]

theorem Refines.append (p : Refines A C L) (q : Refines C D M) :
    Refines A D (L ++ M) := by
  induction p with
  | stop => exact q
  | split u v a b t ih => exact .split u v a b (ih q)

theorem Refines.chain (p : Refines A C L) (q : Refines C D M) :
    extensions A C * extensions C D = extensions A D := by
  rw [← p.count,← q.count,← (p.append q).count, List.prod_append]

theorem online_regret (p : Refines A C L) :
    bits (extensions A C) ≤ (L.map bits).sum ∧
    (L.map bits).sum ≤ bits (extensions A C) + (L.length - 1) := by
  rw [← p.count]
  exact rounding_sum _ p.facts.2

lemma choose_separate (m n k l : ℕ) :
    m.choose k * n.choose l ≤ (m+n).choose (k+l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f:=fun p : ℕ × ℕ => m.choose p.1 * n.choose p.2)
    (fun _ _ => Nat.zero_le _) (show (k,l) ∈ Finset.antidiagonal (k+l) by simp)

theorem separate_blocks (t : List (ℕ × ℕ)) :
    (t.map (fun p => p.1.choose p.2)).prod ≤
    (t.map Prod.fst).sum.choose (t.map Prod.snd).sum := by
  induction t with
  | nil => simp
  | cons p t h =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    exact le_trans (Nat.mul_le_mul_left _ h) (choose_separate ..)

/-- Physical budget conversion: an internal header of at most 72 bits, two
termination bits and up to seven bits of padding per emitted record. -/
theorem rolling_wire (r : ℕ) (t : List (ℕ × ℕ)) (paid : ℕ)
    (h : ∀ p ∈ t, p.2 ≤ p.1)
    (hlen : t.length ≤ r)
    (hpaid : paid ≤ (t.map (fun p => bits (p.1.choose p.2))).sum + 81*r) :
    paid ≤ bits ((t.map Prod.fst).sum.choose (t.map Prod.snd).sum) + 82*r := by
  let z := t.map (fun p => p.1.choose p.2)
  have hpos : ∀ x ∈ z, 0 < x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Nat.choose_pos (h _ ha)
  have hp := (rounding_sum z hpos).2
  have hl : (z.map bits).sum = (t.map (fun p => bits (p.1.choose p.2))).sum := by
    simp [z,Function.comp_def]
  have hn : z.length = t.length := by simp [z]
  have hh : bits z.prod ≤ bits ((t.map Prod.fst).sum.choose (t.map Prod.snd).sum) :=
    bits_mono (separate_blocks t)
  omega

end E84
