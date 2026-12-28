import Std

/- The lower bound of the reset trade-off. At a first exposure, a newly
   counted coordinate must cover the baseline plus all earlier counts.
   The matching construction inserts exactly that many new triples.
   The alphabet construction and transcript argument are separate. -/
namespace Sessions

def need (r k : Nat) := (r-2)*(2^k-1)

theorem grow (r k : Nat) :
    need r (k+1) = need r k + (r-2 + need r k) := by
  have h : 0<2^k := Nat.pow_pos (by decide)
  have e : 2^(k+1)-1 = (2^k-1)+(1+(2^k-1)) := by
    rw [Nat.pow_succ]
    omega
  unfold need
  rw [e,Nat.mul_add,Nat.mul_add,Nat.mul_one]

def total (n : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total n k + n k

-- It is enough to use the counts at the first time each coordinate can
-- matter, since no count can decrease during an append-only session.
theorem bound (r : Nat) (n : Nat → Nat) (k : Nat) (hr : 3 ≤ r)
    (visible : ∀ i, i<k → r+total n i+n i ≤ 2*n i+2) :
    need r k ≤ total n k := by
  induction k with
  | zero => simp [need,total]
  | succ k ih =>
    have smaller := ih (fun i hi => visible i (by omega))
    have fresh := visible k (by omega)
    rw [grow,total]
    omega

def plan (r i : Nat) := r-2 + need r i

theorem attain (r k : Nat) : total (plan r) k = need r k := by
  induction k with
  | zero => simp [total,need]
  | succ k ih =>
    rw [total,grow,ih]
    rfl

theorem bit (r k : Nat) (h : 3 ≤ r) (b : Nat) :
    r + total (plan r) k + plan r k ≤ 2 * (plan r k + b) ↔ b ≥ 1 := by
  rw [attain]
  unfold plan
  omega

theorem monotone (r p q : Nat) (hq : p≤q) : need r p ≤ need r q := by
  induction q with
  | zero => have := Nat.eq_zero_of_le_zero hq; subst p; exact Nat.le_refl _
  | succ q ih =>
    by_cases e : p = q+1
    · exact e ▸ Nat.le_refl (need r (q+1))
    · have := ih (by omega)
      rw [grow]
      omega

-- Moving one coordinate from a larger to a smaller group cannot cost more.
theorem balance (r p q : Nat) (h : p≤q) :
    need r (p+1) + need r q ≤ need r p + need r (q+1) := by
  rw [grow,grow r q]
  have := monotone r p q h
  omega

#print axioms grow
#print axioms bound
#print axioms attain
#print axioms bit
#print axioms balance
end Sessions
