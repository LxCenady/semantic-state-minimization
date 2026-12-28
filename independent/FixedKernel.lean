import Past

/-! A core lower-bound argument of Theorem 12.  Even arbitrary finite
control cannot compensate for a fixed counter that forgets a required
score along an integer kernel direction. This does NOT prove the linear
algebra kernel/row-span equivalence, nor the full asymptotic theorem. -/
namespace SSM.FixedKernel

/-- An infinite family with pairwise distinct answers cannot be encoded
into a finite list of control states. -/
theorem finite_control_obstruction {S Y : Type} (all : List S) (full : ∀ s, s ∈ all)
    (control : Nat → S) (read : S → Y) (answer : Nat → Y)
    (correct : ∀ t, read (control t) = answer t)
    (distinct : ∀ x y, answer x = answer y → x = y) : False := by
  have inject : ∀ x y, control x = control y → x = y := by
    intro x y eq
    apply distinct
    rw [← correct x,← correct y,eq]
  let xs := (List.range (all.length+1)).map control
  have nd : xs.Pairwise Ne := by
    unfold xs
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro x y h eq
    have := inject x y eq
    omega
  have bound := Past.length_le xs all nd (fun s _ => full s)
  simp [xs] at bound
  omega

variable {C S V : Type}
abbrev Vector (C : Type) := C → Int

def line (x u : Vector C) (t : Nat) : Vector C := fun i => x i + (t:Int)*u i

def InDomain (domain : C → Prop) (x : Vector C) : Prop :=
  ∀ i, 0 ≤ x i ∧ (¬ domain i → x i = 0)

/-- Every finite line segment in an integral direction supported on the
specified columns can be shifted into nonnegative count vectors. -/
theorem positive_segment (domain : C → Prop) (u : Vector C)
    (supported : ∀ i, ¬ domain i → u i = 0) (n : Nat) :
    ∃ x : Vector C, ∀ t ≤ n, InDomain domain (line x u t) := by
  let x : Vector C := fun i => (n:Int) * max 0 (-u i)
  refine ⟨x, ?_⟩
  intro t ht i
  have nonneg : 0 ≤ (t:Int) := by omega
  have tle : (t:Int) ≤ n := by omega
  have abs : -(max 0 (-u i)) ≤ u i := by omega
  have p := Int.mul_le_mul_of_nonneg_left abs nonneg
  have q := Int.mul_le_mul_of_nonneg_right tle (by omega : 0 ≤ max 0 (-u i))
  rw [Int.mul_neg] at p
  constructor
  · unfold line x
    omega
  · intro bad
    simp [line,x,supported i bad]

/-- If counters collide on an integral kernel direction and a required row
has nonzero slope, no arbitrary finite control can make the summary exact.
The domain predicate represents specified columns of that row; `count`
inputs are nonnegative integer vectors, not arbitrary rational histories.
The linearity identities are explicit hypotheses, to be discharged for a
concrete rational matrix in the general Theorem 12 proof. -/
theorem fixed_kernel_obstruction (domain : C → Prop) (u : Vector C)
    (supported : ∀ i, ¬ domain i → u i = 0)
    (all : List S) (full : ∀ s, s ∈ all)
    (counters : Vector C → V) (row : Vector C → Int)
    (ctrl : Vector C → S) (read : V → S → Int)
    (correct : ∀ x, InDomain domain x → read (counters x) (ctrl x) = row x)
    (constant_counters : ∀ x t, counters (line x u t) = counters x)
    (nonzero_slope : row u ≠ 0)
    (linear_row : ∀ x t, row (line x u t) = row x + (t:Int)*row u) : False := by
  obtain ⟨x, legal⟩ := positive_segment domain u supported all.length
  let xs := (List.range (all.length+1)).map (fun t => ctrl (line x u t))
  have inject : ∀ t s, t ≤ all.length → s ≤ all.length → ctrl (line x u t) = ctrl (line x u s) → t = s := by
    intro t s ht hs eq
    have a := correct (line x u t) (legal t ht)
    have b := correct (line x u s) (legal s hs)
    rw [constant_counters,linear_row] at a b
    rw [eq] at a
    have prod : (t:Int)*row u = (s:Int)*row u := by omega
    have eqts := Int.eq_of_mul_eq_mul_right nonzero_slope prod
    omega
  have nd : xs.Pairwise Ne := by
    unfold xs
    apply List.Pairwise.imp_of_mem (R := fun t s : Nat => t < s) _ List.pairwise_lt_range |> (List.pairwise_map.mpr ·)
    intro t s ht hs order eq
    have ht' : t ≤ all.length := by simp only [List.mem_range] at ht; omega
    have hs' : s ≤ all.length := by simp only [List.mem_range] at hs; omega
    have same := inject t s ht' hs' eq
    omega
  have bound := Past.length_le xs all nd (fun s _ => full s)
  simp [xs] at bound
  omega

end SSM.FixedKernel
#print axioms SSM.FixedKernel.finite_control_obstruction
#print axioms SSM.FixedKernel.positive_segment
#print axioms SSM.FixedKernel.fixed_kernel_obstruction
