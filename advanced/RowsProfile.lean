import RowsOnline
import RowsGrid

/-! The full-profile assertion of Theorem 6 for every finite menu and all
N,K, with explicit constants independent of both parameters. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
open scoped Classical

def scale (N K : ℕ) := N / (K+1) + 1

theorem scale_gt (N K : ℕ) : N < scale N K * (K+1) :=
  (Nat.div_lt_iff_lt_mul (Nat.succ_pos K)).mp (Nat.lt_succ_self _)

theorem width_scale (L N K : ℕ) :
    Program.spanWidth (L+1) N K ≤ 4*(L+1) * scale N K := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < max K 1)).mpr
  calc
    2*((L+1)*N) = (2*(L+1))*N := by ring
    _ < (2*(L+1))*(scale N K*(K+1)) :=
      Nat.mul_lt_mul_of_pos_left (scale_gt N K) (by omega)
    _ ≤ (2*(L+1))*(scale N K*(2*max K 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

def factor (r q : ℕ) := 2*(r+1)*(q+1)

theorem grid_fit (N K r q b : ℕ) (le : r ≤ b) :
    r*(N/(K+1)/factor b q) * (2*(K+1+q)) ≤ N := by
  let m := N/(K+1)/factor b q
  have h : K+1+q ≤ (q+1)*(K+1) := by nlinarith
  calc
    _ = m * (2*r*(K+1+q)) := by unfold m; ring
    _ ≤ m * (2*(b+1)*((q+1)*(K+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) h)
    _ = m * factor b q * (K+1) := by unfold factor; ring
    _ ≤ (N/(K+1))*(K+1) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ N := Nat.div_mul_le_self _ _

theorem grid_scale (N K b q : ℕ) :
    scale N K ≤ factor b q * (N/(K+1)/factor b q+1) := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (show 0 < factor b q by unfold factor; positivity)).mp
    (Nat.lt_succ_self _)

namespace Menu
variable {I A : Type} {L : ℕ} [Fintype A] (d : I → Dictionary A L)

def controller : Program A I (L+1) where
  Q i := (d i).State
  finite _ := inferInstance
  c i := (d i).machine
  f x i := (d i).savings x
  tracks i := (d i).tracks
  defect i x y := ((d i).defect x y).trans (by omega)
  bound i w := by
    rw [Dictionary.savings,abs_of_nonneg (Int.ofNat_nonneg _)]
    have h := (d i).best_bound w
    exact_mod_cast (show (d i).best w ≤ (L+1)*w.length by rw [Nat.succ_mul]; omega)

theorem target : (controller d).target = profile d := rfl

omit [Fintype A] in
theorem profile_zero : profile d [] = 0 := by
  funext i
  simp [profile,(d i).zero]

omit [Fintype A] in
theorem profile_singleton (a : A) : profile d [a] = 0 := by
  funext i
  simp [profile,(d i).singleton]

variable [Fintype I]

omit [Fintype A] in
theorem rho_bound (K : ℕ) : rho (profile d) K ≤ Fintype.card I := by
  simpa [rho] using (tailSpace (profile d) K).finrank_le

/-- An explicit state type, an initialization, a symbol/separator transition
and a decoder valid simultaneously at every stopping time through N. -/
theorem profile_upper (N K : ℕ) :
    Fintype.card ((controller d).State N K) ≤
      (Fintype.card (controller d).Control * (4*(L+1)) ^ Fintype.card I) *
      scale N K ^ rho (profile d) K ∧
    ∃ (init : (controller d).State N K)
      (update : (controller d).State N K → Option A → (controller d).State N K)
      (decode : (controller d).State N K → Table A → I → ℚ),
      ∀ x : Stream A, x.length ≤ N →
        decode (x.foldl update init) (pooled K (rows x)) = score (profile d) (rows x) := by
  refine ⟨?_,(controller d).upper N K⟩
  rw [Program.state_count,target,mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.pow_le_pow_left (width_scale L N K) _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (rho_bound d K))

/-- The grid is valid also for an arbitrary exact linear projection.
This does not assume winner selection or value readout is injective. -/
theorem projected_pairs {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (P : (I → ℚ) →ₗ[ℚ] E) (K : ℕ) :
    Nonempty (Pairs (P ∘ profile d) K (2*(K+1+Fintype.card (State d)))
      (rho (P ∘ profile d) K)) :=
  pairs_exist _ (by simp [profile_zero]) (by simp [profile_singleton]) (short d P K)

/-- Any exact encoder, even with free length and no online restriction. -/
theorem profile_lower (N K : ℕ) {S : Type} [Fintype S]
    (encode : Stream A → S) (read : S → ℕ → Table A → I → ℚ)
    (ok : ∀ x, x.length ≤ N → read (encode x) x.length (pooled K (rows x)) =
      score (profile d) (rows x)) :
    scale N K ^ rho (profile d) K ≤
      factor (Fintype.card I) (Fintype.card (State d)) ^ Fintype.card I * Fintype.card S := by
  let q := Fintype.card (State d)
  let b := Fintype.card I
  let r := rho (profile d) K
  let m := N/(K+1)/factor b q
  obtain ⟨pairs⟩ : Nonempty (Pairs (profile d) K (2*(K+1+q)) r) :=
    projected_pairs d LinearMap.id K
  have le : r ≤ b := rho_bound d K
  have h : (m+1)^r ≤ Fintype.card S :=
    pairs.lower (profile_zero d) (grid_fit N K r q b le) encode read ok
  refine (Nat.pow_le_pow_left (grid_scale N K b q) r).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by unfold factor; positivity) le) h

end Menu
end
end SSM.Rows
#print axioms SSM.Rows.Menu.profile_upper
#print axioms SSM.Rows.Menu.projected_pairs
#print axioms SSM.Rows.Menu.profile_lower
