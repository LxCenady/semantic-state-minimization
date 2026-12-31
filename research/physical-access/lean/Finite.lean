import Selector
import Mathlib.Logic.Equiv.Fin.Basic

/-!
No giant codebook is required in the wide-message regime. Each resident record
is an address bucket together with the high part of the selected word.
All sizes in pre_exact are integers. There is no appeal to a rate limit.
-/
noncomputable section
namespace E82.Selector
open Finset

/-- d address buckets of r pages each; u high words; m possible low words. -/
theorem bucket_scheme (K d r u m : ℕ) [NeZero d] [NeZero r] [NeZero u] [NeZero m] :
    Pre K (d*r) (u*m) m r ((d*u)^K) := by
  let A : Fin d × Fin r ≃ Fin (d*r) := finProdFinEquiv
  let V : Fin u × Fin m ≃ Fin (u*m) := finProdFinEquiv
  let B : Track K d u ≃ Fin ((d*u)^K) := Fintype.equivFinOfCardEq (card_track K d u)
  let index := fun (z : Track K (d*r) (u*m)) i =>
    ((A.symm (z i).1).1, (V.symm (z i).2).1)
  let pages := fun (a : Fin d) => univ.image fun j : Fin r => A (a,j)
  let E : Fin ((d*u)^K) → Fin K → Cell (d*r) (u*m) m :=
    fun c i => ⟨pages (B.symm c i).1, fun y => V ((B.symm c i).2,y),fun _ => 0⟩
  apply pre_iff.mpr
  refine ⟨E,?_,?_⟩
  · intro c i
    exact card_image_le.trans_eq (card_fin _)
  · intro z
    refine ⟨B (index z), fun i => ?_⟩
    change ((z i).1,(z i).2) ∈ region (E (B (index z)) i)
    rw [in_region]
    simp only [E, B.symm_apply_apply, index]
    have hit : (z i).1 ∈ pages (A.symm (z i).1).1 :=
      mem_image.mpr ⟨(A.symm (z i).1).2, mem_univ _, A.apply_symm_apply _⟩
    rw [if_pos hit]
    exact ⟨(V.symm (z i).2).2,V.apply_symm_apply _⟩

theorem expansion (x y k : ℕ) :
    x*(x+y)^k ≤ x*x^k + k*y*(x+y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy := Nat.mul_le_mul_left (x*y) (Nat.pow_le_pow_left (Nat.le_add_right x y) k)
    calc
      x*(x+y)^(k+1) = x*(x+y)^k*(x+y) := by ring
      _ ≤ (x*x^k+k*y*(x+y)^k)*(x+y) := Nat.mul_le_mul_right _ ih
      _ = x*x^(k+1)+k*y*(x+y)^(k+1)+x*y*x^k := by ring
      _ ≤ x*x^(k+1)+k*y*(x+y)^(k+1)+x*y*(x+y)^k := Nat.add_le_add_left hy _
      _ ≤ x*x^(k+1)+(k+1)*y*(x+y)^(k+1) := by
        have h := Nat.mul_le_mul_right ((x+y)^k) (Nat.mul_le_mul_right y (Nat.le_add_right x y))
        calc
          _ ≤ x*x^(k+1)+k*y*(x+y)^(k+1)+(x+y)*y*(x+y)^k := Nat.add_le_add_left h _
          _ = _ := by ring

theorem less_than_double (x y k : ℕ) (small : 2*k*y < x) :
    (x+y)^k < 2*x^k := by
  have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) small
  have h := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (n := k) (Nat.add_pos_left hx y))
  have h' := expansion x y k
  rw [show 2*k*y = 2*(k*y) by ring, Nat.mul_assoc 2] at h
  apply Nat.lt_of_mul_lt_mul_left (a := x)
  rw [show x*(2*x^k) = 2*(x*x^k) by ring]
  omega

/-- If the covering relaxation saves less than one bit, the simple bucket
index is EXACT for ANY joint cache and zero-error local preplanned encoder.
The query receives b bits. There are 2^d buckets of r pages; each page has
v+b bits. -/
theorem pre_exact (K d r v b : ℕ) [NeZero r]
    (wide : 2*K*(2^d-1) < 2^b) :
    IsLeast {S : ℕ | Pre K (2^d*r) (2^v*2^b) (2^b) r (2^S)} (K*(d+v)) := by
  constructor
  · change Pre K (2^d*r) (2^v*2^b) (2^b) r (2^(K*(d+v)))
    rw [Nat.mul_comm K, pow_mul, pow_add]
    exact bucket_scheme _ _ _ _ _
  · intro S feasible
    change Pre K (2^d*r) (2^v*2^b) (2^b) r (2^S) at feasible
    have hr : r ≤ 2^d*r := by
      simpa only [one_mul] using Nat.mul_le_mul_right r (Nat.one_le_pow d 2 (by decide))
    have low := pre_lower hr feasible
    have rhs : 2*K*(2^d*r-r) < r*2^b := by
      have aux := Nat.mul_lt_mul_of_pos_right wide (Nat.pos_of_ne_zero (NeZero.ne r))
      rw [Nat.mul_assoc (2*K), Nat.sub_mul, one_mul, Nat.mul_comm (2^b)] at aux
      exact aux
    have strict := (Nat.mul_lt_mul_of_pos_left (less_than_double _ _ _ rhs)
      (Nat.pow_pos (n := S) (by decide : 0 < 2)))
    have final := lt_of_le_of_lt low strict
    rw [show 2^d*r*(2^v*2^b) = (2^d*2^v)*(r*2^b) by ring,
        mul_pow, ← pow_add, ← pow_mul, ← Nat.mul_assoc (2^S), ← pow_succ] at final
    have cut := Nat.lt_of_mul_lt_mul_right final
    have bound := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cut
    rw [Nat.mul_comm K]
    exact Nat.le_of_lt_succ bound

end E82.Selector
#print axioms E82.Selector.bucket_scheme
#print axioms E82.Selector.expansion
#print axioms E82.Selector.less_than_double
#print axioms E82.Selector.pre_exact
