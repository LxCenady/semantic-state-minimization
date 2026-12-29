import TwoScaleComputeElimination

/-! The finite rank procedure applied to both exponents. Bounds are on
the reduced numerators and denominators of *every* saved matrix, with
one schedule of at most q+d full scans per matrix. -/
namespace SSM.TwoScale.Compute
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ}


theorem reduced {D x : ℚ} {A B : ℕ} (nz : D ≠ 0) (den : Small A D)
    (num : Small B (D*x)) : x.num.natAbs ≤ B ∧ x.den ≤ A := by
  obtain ⟨a,rfl,ha⟩ := den
  obtain ⟨b,e,hb⟩ := num
  have ne : a ≠ 0 := by exact_mod_cast nz
  have eq : x = Rat.divInt b a := by rw [Rat.divInt_eq_div,e,mul_div_cancel_left₀ _ nz]
  rw [eq]
  constructor
  · by_cases z : b = 0
    · simp [z,Rat.divInt_eq_div]
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr z)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd b ne))).trans hb
  · have h := Nat.le_of_dvd (Int.natAbs_pos.mpr ne)
      (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd b a))
    rw [Int.natAbs_natCast] at h
    exact h.trans ha

variable {I J : Type} [Fintype I] [Fintype J]

def cells (I J : Type) [Fintype I] [Fintype J] := (Finset.univ : Finset (I × J)).toList

def scan (X : Matrix I J ℚ) := rounds (cells I J) X (Fintype.card J)

theorem scan_rank (X : Matrix I J ℚ) : (scan X).1 = X.rank :=
  rank_exact _ (by simp [cells]) X

/-- The list length bounds a pivot search and a full update. The column
count is the number of rounds. Lookup is over a single saved list. -/
def Sized (rows cols w : ℕ) (X : Matrix I J ℚ) : Prop :=
  (cells I J).length ≤ rows * cols ∧ Fintype.card J ≤ cols ∧
  ∀ n i j, let x := (rounds (cells I J) X n).2 i j
           let cap := 2 ^ ((cols+1+w)*(cols+1))
           x.num.natAbs ≤ cap ∧ x.den ≤ cap

theorem sized {rows cols w : ℕ} (X : Matrix I J ℚ)
    (height : Fintype.card I ≤ rows) (width : Fintype.card J ≤ cols)
    (entry : ∀ i j, Small (2^w) (X i j)) : Sized rows cols w X := by
  refine ⟨by simpa only [cells,Finset.length_toList,Finset.card_univ,Fintype.card_prod]
    using Nat.mul_le_mul height width,width,?_⟩
  intro n i j
  have full : ∀ e, e ∈ cells I J := by simp [cells]
  obtain ⟨D,hD⟩ := rounds_bound _ full entry n
  obtain ⟨ne,den,num⟩ := quotient_bound hD i j
  have rk := (rounds_rank _ full X n).1
  have le := X.rank_le_card_width.trans width
  have cap (m : ℕ) (hm : m ≤ cols+1) :
      cost (2^w) m ≤ 2 ^ ((cols+1+w)*(cols+1)) :=
    (cost_bits le_rfl _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.add_le_add_right hm w) hm))
  exact reduced ne (den.mono (cap _ (by omega))) (num.mono (cap _ (by omega)))

variable (M : System Q A (Fin d)) [Fintype Q] [Fintype A] (R : Routes (graph M))

theorem all_sizes (j b : ℕ) (h : WeightBound M (2^b)) :
    let rows := Fintype.card Q ^ 2 * Fintype.card A
    let cols := Fintype.card Q + d
    let w := 2 + Fintype.card Q ^ 2 + b
    Sized rows cols w (fastMatrix M R) ∧ Sized rows cols w (B M j) ∧
      Sized rows cols w (BY M j) := by
  let q := Fintype.card Q
  have cap : 4 * q^2 * 2^b ≤ 2^(2+q^2+b) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le)
  have bcap : max 2 (2*2^b) ≤ 2^(2+q^2+b) := by
    rw [pow_add]
    have two : 2 ≤ 2^(2+q^2) := Nat.le_self_pow (by omega) _
    exact max_le (two.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      (Nat.mul_le_mul_right _ two)
  refine ⟨sized _ (internal_size M) (by simp) (fun e i => (fast_entry M R h e i).mono cap),
    sized _ (certificate_size M j) (Nat.le_add_right _ _)
      (fun e i => (B_entry M j e i).mono ((le_max_left _ _).trans bcap)),
    sized _ (certificate_size M j) (by simp)
      (fun e i => (BY_entry M h j e i).mono bcap)⟩

def exponents (K : ℕ) :=
  let j := min (K-1) (Fintype.card Q-1)
  ((scan (fastMatrix M R)).1,(scan (BY M j)).1 - (scan (B M j)).1)

theorem compute (K : ℕ) (z : Q → Vec d) (norm : Normal M.step (pay M) z) :
    exponents M R K = (h M,r M z K) := by
  simp only [exponents,scan_rank,h_formula M R,r_formula M z norm K]

end
end SSM.TwoScale.Compute

#print axioms SSM.TwoScale.Compute.all_sizes
#print axioms SSM.TwoScale.Compute.compute
