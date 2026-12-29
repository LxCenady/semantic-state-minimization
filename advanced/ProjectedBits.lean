import ProjectedSnapshot

/-! Both exact minima on the physical recurrence, and the fixed-length
bit cost of a stationary online code with all prefixes legal. -/
namespace SSM.Digits
noncomputable section
open scoped Classical
open Real
variable {D J A V : Type} [AddCommGroup V] [Module ℝ V]
variable {r s ε : ℝ} {L : ℕ}
variable (d : Alphabet D J r s) (write : A → V) (P : V →ₗ[ℝ] (J → ℝ)) (project : A → D)

def OnlineSize (r s : ℝ) (write : A → V) (P : V →ₗ[ℝ] (J → ℝ)) (ε : ℝ) (m : ℕ) :=
  ∃ (init : Fin m) (update : A → Fin m → Fin m) (read : Fin m → J → ℝ),
    ∀ (w : List A) j, |read (w.foldr update init) j - P (state r s write w) j| ≤ ε

theorem online_eq (hits : ∀ a j, s * P (write a) j = d.inc (project a) j) :
    OnlineSize r s write P ε = feasibleSize d project ε := by
  funext m
  simp only [OnlineSize,feasibleSize,projection d write P project hits]

variable [Fintype D]

theorem both_minima (hits : ∀ a j, s * P (write a) j = d.inc (project a) j)
    (onto : Function.Surjective project)
    (hl : 0 < L) (tol : r^L ≤ 2*ε) (strict : 2*ε < s*r^(L-1)/(1-r^L)) :
    IsLeast {m | SnapshotSize r s write P ε m} (Fintype.card D ^ L) ∧
    IsLeast {m | OnlineSize r s write P ε m} (Fintype.card D ^ L) := by
  refine ⟨snapshot_optimal d write P project hits onto hl tol strict,?_⟩
  rw [online_eq d write P project hits]
  constructor
  · cases L with
    | zero => omega
    | succ k => exact achieves d project onto k tol
  · rintro m ⟨z,u,f,ok⟩
    simpa only [Fintype.card_fin] using snapshot_lower d project onto hl strict
      (fun w => w.foldr u z) (fun x _ => f x) ok

theorem rounding_bit {m : ℕ} (pos : 0 < m) :
    |(Nat.clog 2 m : ℝ) - log m / log 2| < 1 := by
  have hb : 1 < (2:ℕ) := by decide
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  by_cases e : m = 1
  · simp [e]
  have ge : 1 < m := by omega
  have lo := log_le_log (by positivity : (0:ℝ) < m)
    (show (m:ℝ) ≤ 2^Nat.clog 2 m by exact_mod_cast Nat.le_pow_clog hb m)
  have hi := log_lt_log (by positivity : (0:ℝ) < 2^(Nat.clog 2 m).pred)
    (show (2:ℝ)^(Nat.clog 2 m).pred < m by
      exact_mod_cast Nat.pow_pred_clog_lt_self hb ge)
  rw [log_pow] at lo hi
  have h : ((Nat.clog 2 m).pred:ℝ) + 1 = Nat.clog 2 m := by
    exact_mod_cast Nat.succ_pred_eq_of_pos (Nat.clog_pos hb ge)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ two).mpr lo)),
    sub_lt_comm,lt_div_iff₀ two,← h]
  linarith

theorem integer_bit_rate (hits : ∀ a j, s * P (write a) j = d.inc (project a) j)
    (onto : Function.Surjective project) (he : 0 < ε) (hs : 2*ε < r) :
    ∃ b : ℕ, IsLeast {k : ℕ | ∃ m ≤ 2^k, OnlineSize r s write P ε m} b ∧
      let a := log (Fintype.card D) / log (1/r)
      |(b:ℝ) - a * (log (1/ε) / log 2)| < 1 + (log (Fintype.card D) / log 2 + a) := by
  obtain ⟨m,hm,h⟩ := bit_rate d project onto he hs
  rw [online_eq d write P project hits]
  have pos : 0 < m := by
    obtain ⟨init,_,_,_⟩ := hm.1
    exact Nat.zero_lt_of_lt init.isLt
  refine ⟨Nat.clog 2 m,⟨⟨m,Nat.le_pow_clog (by decide : 1 < 2) m,hm.1⟩,?_⟩,?_⟩
  · rintro k ⟨l,hl,ok⟩
    exact (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp ((hm.2 ok).trans hl)
  · exact lt_of_le_of_lt (abs_sub_le _ (log m / log 2) _)
      (add_lt_add_of_lt_of_le (rounding_bit pos) h)

end
end SSM.Digits
#print axioms SSM.Digits.both_minima
#print axioms SSM.Digits.integer_bit_rate
