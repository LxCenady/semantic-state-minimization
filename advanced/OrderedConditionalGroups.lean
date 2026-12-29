import OrderedConditionalBlock

/-! Groups have increasing numbers of new runs. Within each group the
terminal weights include one copy of the suffix interval per possible cut. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (a : A) (W : Pattern A B → ℕ) (s : Pattern A B) (n : ℕ)

def weight (k : ℕ) (t : Pattern A B) := n.choose k * W t

theorem mass_mul (ban : Finset B) (k j : ℕ) :
    mass a (weight W n j) s ban k = n.choose j * mass a W s ban k := by
  induction s generalizing ban k with
  | nil => cases k <;> simp [mass,weight]
  | cons p s ih =>
    obtain ⟨c,b⟩ := p
    cases k with
    | zero => rfl
    | succ k =>
      rw [mass]
      conv_rhs => rhs; rw [mass]
      split <;> simp only [ih,Nat.mul_add]

def width (k : ℕ) := n.choose k * mass a W s ∅ (k+1)
def start (k : ℕ) := ∑ j ∈ Finset.range k, width a W s n j
def limit := min (n+1) (cells a s)
def total := start a W s n (limit a s n)

theorem start_step (k : ℕ) :
    start a W s n (k+1) = start a W s n k + width a W s n k := Finset.sum_range_succ _ _

theorem start_mono : Monotone (start a W s n) :=
  monotone_nat_of_le_succ fun k => by rw [start_step]; exact Nat.le_add_right _ _

theorem width_zero (k : ℕ) (h : limit a s n ≤ k) : width a W s n k = 0 := by
  unfold limit at h
  rw [width]
  by_cases e : n < k
  · rw [Nat.choose_eq_zero_of_lt e,Nat.zero_mul]
  · rw [mass_zero a W s ∅ _ (by omega : cells a s < k+1),Nat.mul_zero]

def groupOf (r : ℕ) :=
  Nat.findGreatest (fun k => start a W s n k ≤ r) (limit a s n)

theorem join (k r : ℕ) (hr : r < mass a (weight W n k) s ∅ (k+1)) :
    start a W s n k + r < total a W s n ∧
      groupOf a W s n (start a W s n k + r) = k := by
  rw [mass_mul] at hr
  change r < width a W s n k at hr
  have fit : k < limit a s n := by
    by_contra e
    rw [width_zero _ _ _ _ _ (not_lt.mp e)] at hr
    omega
  have h : start a W s n k + r < start a W s n (k+1) := by
    rw [start_step]
    exact Nat.add_lt_add_left hr _
  refine ⟨h.trans_le (start_mono a W s n fit),Nat.findGreatest_eq_iff.mpr
    ⟨fit.le,fun _ => Nat.le_add_right _ _,?_⟩⟩
  intro j hj _
  exact not_le.mpr (h.trans_le (start_mono a W s n hj))

theorem separate (r : ℕ) (h : r < total a W s n) :
    let k := groupOf a W s n r
    start a W s n k ≤ r ∧ r - start a W s n k < mass a (weight W n k) s ∅ (k+1) := by
  let k := groupOf a W s n r
  have lo : start a W s n k ≤ r :=
    Nat.findGreatest_spec (P:=fun j => start a W s n j ≤ r) (Nat.zero_le _)
      (by simp [start])
  have fit : k < limit a s n := by
    by_contra e
    exact not_lt.mpr ((start_mono a W s n (not_lt.mp e)).trans lo) h
  have hi : r < start a W s n (k+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=fun j => start a W s n j ≤ r) (Nat.lt_succ_self k) fit)
  rw [start_step,width] at hi
  refine ⟨lo,?_⟩
  dsimp only
  rw [mass_mul]
  unfold k at *
  omega

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.mass_mul
#print axioms SSM.OrderedWorkload.Conditional.join
#print axioms SSM.OrderedWorkload.Conditional.separate
