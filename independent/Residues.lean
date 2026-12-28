import Interaction

/-! Integer residue decoding and exact endpoint reconstruction used by
manuscript Sections 3.3 and 4. The average/cut-error bound is separate. -/
namespace SSM.Residues

def decode (lower modulus residue : Int) := lower + (residue - lower) % modulus

/-- Every integer in a known interval of width < modulus can be reconstructed
from its residue alone. No approximation or finite sample is used. -/
theorem decode_exact (x lower modulus : Int) (lo : lower ≤ x)
    (hi : x < lower + modulus) : decode lower modulus (x % modulus) = x := by
  unfold decode
  rw [Int.emod_sub_emod, Int.emod_eq_of_lt (by omega : 0 ≤ x - lower) (by omega : x - lower < modulus)]
  omega

theorem unique_in_interval (x y lower modulus : Int) (lx : lower ≤ x) (ly : lower ≤ y)
    (hx : x < lower + modulus) (hy : y < lower + modulus) (congr : x % modulus = y % modulus) : x = y := by
  rw [← decode_exact x lower modulus lx hx, congr, decode_exact y lower modulus ly hy]

theorem update_residue (x increment modulus : Int) :
    (x % modulus + increment) % modulus = (x + increment) % modulus :=
  Int.emod_add_emod x modulus increment

open Interaction

/-- Endpoint-difference sum for each right endpoint; unlike the existing
intervals lemma this allows nonzero single-letter rewards. -/
theorem endpoint_column (g : Score) (zero : ∀ i, g i i = 0) (j : Nat) :
    prefixSum (fun i => rectangle g i j) j + g j (j+1) = g 0 (j+1) - g 0 j := by
  have h := telescope (fun i => g i (j+1) - g i j) j
  have eq : (fun i => rectangle g i j) =
      (fun i => (g i (j+1) - g i j) - (g (i+1) (j+1) - g (i+1) j)) := by
    funext i
    unfold rectangle
    omega
  rw [eq,h,zero]
  omega

/-- Every interval score is reconstructed by all endpoint terms over its
nonempty intervals (singleton terms included exactly). -/
theorem endpoint_reconstruction (g : Score) (zero : ∀ i, g i i = 0) (n : Nat) :
    prefixSum (fun j => prefixSum (fun i => rectangle g i j) j + g j (j+1)) n = g 0 n := by
  induction n with
  | zero => simp [prefixSum,zero]
  | succ n ih =>
    rw [prefixSum,ih,endpoint_column g zero n]
    omega

end SSM.Residues
#print axioms SSM.Residues.decode_exact
#print axioms SSM.Residues.unique_in_interval
#print axioms SSM.Residues.update_residue
#print axioms SSM.Residues.endpoint_reconstruction
