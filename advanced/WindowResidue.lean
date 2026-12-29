import WindowAverage
import Residues

/-! Exact integer readout with a predetermined state alphabet. -/
namespace SSM.Window
open SSM.Exposed
noncomputable section

def width (E K : ℕ) := 2*E/K + 1

theorem width_pos (E K : ℕ) : 0 < width E K := Nat.succ_pos _

def save (E K : ℕ) (x : ℤ) : Fin (width E K) :=
  let m : ℤ := width E K
  have pos : 0 < m := Int.ofNat_pos.mpr (width_pos _ _)
  ⟨(x % m).toNat,(Int.toNat_lt (Int.emod_nonneg _ pos.ne')).mpr (Int.emod_lt_of_pos _ pos)⟩

theorem save_value (E K : ℕ) (x : ℤ) :
    ((save E K x).val : ℤ) = x % (width E K : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_pos.mpr (width_pos _ _)).ne')

def update {E K : ℕ} (s : Fin (width E K)) (increment : ℤ) := save E K (s.val + increment)

theorem update_save (E K : ℕ) (x increment : ℤ) :
    update (save E K x) increment = save E K (x+increment) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [update,save_value,save_value,save_value,Residues.update_residue]

/-- Largest integer compatible with the upper endpoint, minus the
diameter of the possible integer interval. -/
def lower (E K : ℕ) (p : ℤ) := (p + E) / K - 2*(E:ℤ)/K

def read (E K : ℕ) (p : ℤ) (s : Fin (width E K)) : ℤ :=
  Residues.decode (lower E K p) (width E K) s.val

theorem exact_read {E K : ℕ} (pos : 0 < K) (x p : ℤ)
    (err : |(K:ℤ)*x - p| ≤ (E:ℤ)) : read E K p (save E K x) = x := by
  have kp : (0:ℤ) < K := Int.ofNat_pos.mpr pos
  obtain ⟨lo,hi⟩ := abs_le.mp err
  have left : (p+E)/(K:ℤ) ≤ (2*(E:ℤ))/(K:ℤ) + x := by
    rw [← Int.add_mul_ediv_right _ _ kp.ne']
    apply Int.ediv_le_ediv kp
    linarith
  have right : x ≤ (p+E)/(K:ℤ) := (Int.le_ediv_iff_mul_le kp).mpr (by linarith)
  rw [read,save_value]
  apply Residues.decode_exact
  · unfold lower
    omega
  · simp only [width,lower,Int.natCast_add,Int.natCast_ediv,Int.natCast_mul,
      Int.natCast_one]
    change x < (p+E)/(K:ℤ) - 2*(E:ℤ)/K + (2*(E:ℤ)/K+1)
    omega

variable {A : Type} [Fintype A] (f : List A → ℤ)

theorem window_read (zero : f [] = 0) {L K N : ℕ} (h : Defect f L)
    (pos : 0 < K) (x : List A) (len : x.length ≤ N) :
    read (L*N) K (numerator f K (hist K x)) (save (L*N) K (f x)) = f x := by
  apply exact_read pos
  refine (average_error f zero h pos x).trans ?_
  rw [Int.natCast_mul,mul_comm (L:ℤ)]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.ofNat_nonneg _)

end
end SSM.Window
#print axioms SSM.Window.update_save
#print axioms SSM.Window.exact_read
#print axioms SSM.Window.window_read
