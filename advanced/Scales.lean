import Projected

/-! Adjacent exact scales imply an explicit uniform additive bound in bits. -/
namespace SSM.Digits
open Real
noncomputable section
open scoped Classical
variable {D J A : Type} {r s ε : ℝ} (d : Alphabet D J r s)

def feasibleSize (project : A → D) (ε : ℝ) (M : ℕ) : Prop :=
  ∃ (init : Fin M) (update : A → Fin M → Fin M) (read : Fin M → J → ℝ),
    ∀ (w : List A) j, |read (w.foldr update init) j - value d (w.map project) j| ≤ ε

include d in
theorem exact_scale (k : ℕ) :
    r^(k+1) < s*r^(k+1-1)/(1-r^(k+1)) := by
  have lt := pow_lt_one₀ d.pos.le d.small (Nat.succ_ne_zero k)
  rw [lt_div_iff₀ (sub_pos.mpr lt),Nat.add_sub_cancel]
  have pos := pow_pos d.pos (k+1)
  have le : r^(k+1) ≤ s*r^k := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right d.spacing (pow_nonneg d.pos.le _)
  exact lt_of_lt_of_le (by nlinarith [sq_pos_of_pos pos] : r^(k+1)*(1-r^(k+1)) < r^(k+1)) le

variable [Fintype D] (project : A → D)

theorem achieves (onto : Function.Surjective project) (k : ℕ) (h : r^(k+1) ≤ 2*ε) :
    feasibleSize d project ε (Fintype.card D ^ (k+1)) := by
  obtain ⟨⟨z,u,f,ok⟩,card,_⟩ := optimal d project onto (L:=k+1) (ε:=r^(k+1)/2)
    (Nat.succ_pos _) (by linarith) (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact exact_scale d k)
  let e := Fintype.equivFinOfCardEq card
  refine ⟨e z,fun a x => e (u a (e.symm x)),fun x => f (e.symm x),?_⟩
  intro w j
  have eq : w.foldr (fun a x => e (u a (e.symm x))) (e z) = e (w.foldr u z) := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [List.foldr_cons,ih,Equiv.symm_apply_apply]
  simp only [eq,Equiv.symm_apply_apply]
  exact (ok w j).trans (by linarith)

theorem adjacent (onto : Function.Surjective project) (he : 0 < ε) (hs : 2*ε < r) :
    ∃ M k : ℕ, IsLeast {m | feasibleSize d project ε m} M ∧
      r^(k+1) ≤ 2*ε ∧ 2*ε < r^k ∧
      Fintype.card D ^ k ≤ M ∧ M ≤ Fintype.card D ^ (k+1) := by
  have ex : ∃ l : ℕ, r^l ≤ 2*ε := by
    obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 2*ε) d.small
    exact ⟨l,hl.le⟩
  have e : ∃ k, Nat.find ex = k+1 := by
    have h := Nat.find_spec ex
    have nz : Nat.find ex ≠ 0 := by
      intro hz
      rw [hz,pow_zero] at h
      linarith [d.small]
    exact ⟨Nat.find ex - 1,by omega⟩
  obtain ⟨k,hk⟩ := e
  have upper : r^(k+1) ≤ 2*ε := hk ▸ Nat.find_spec ex
  have lower : 2*ε < r^k := lt_of_not_ge (Nat.find_min ex (show k < Nat.find ex by omega))
  have existsM : ∃ m, feasibleSize d project ε m :=
    ⟨_,achieves d project onto k upper⟩
  refine ⟨Nat.find existsM,k,⟨Nat.find_spec existsM,fun _ hm => Nat.find_min' existsM hm⟩,
    upper,lower,?_,Nat.find_min' existsM (achieves d project onto k upper)⟩
  have strict : 2*ε < s*r^(k-1)/(1-r^k) := by
    cases k with
    | zero => rw [pow_one] at upper; linarith
    | succ l => exact lower.trans (exact_scale d l)
  have pos : 0 < k := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,zero_add,pow_one] at upper
    linarith
  obtain ⟨init,u,f,ok⟩ := Nat.find_spec existsM
  simpa only [Fintype.card_fin] using snapshot_lower d project onto pos strict
    (fun w => w.foldr u init) (fun x _ => f x) ok

/-- Uniform additive error for log₂ M. Fixed-length rounding costs less
than one extra bit. The bound also covers a singleton projected alphabet. -/
theorem bit_rate (onto : Function.Surjective project) (he : 0 < ε) (hs : 2*ε < r) :
    ∃ M, IsLeast {m | feasibleSize d project ε m} M ∧
      let a := log (Fintype.card D) / log (1/r)
      |log M / log 2 - a * (log (1/ε) / log 2)| ≤ log (Fintype.card D) / log 2 + a := by
  obtain ⟨M,k,minimal,lo,hi,low,high⟩ := adjacent d project onto he hs
  refine ⟨M,minimal,?_⟩
  let a := log (Fintype.card D) / log (1/r)
  letI : Nonempty D := ⟨d.zero⟩
  have cp : 0 < Fintype.card D := Fintype.card_pos
  have cp' : 0 < (Fintype.card D : ℝ) := by exact_mod_cast cp
  have non := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card D by exact_mod_cast cp)
  have bp : 0 < log (1/r) := by rw [one_div,log_inv]; exact neg_pos.mpr (log_neg d.pos d.small)
  have ap : 0 ≤ a := div_nonneg non bp.le
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  have aeq : a * (-log r) = log (Fintype.card D) := by
    rw [← log_inv,← one_div]
    exact div_mul_cancel₀ _ bp.ne'
  have l := log_le_log (pow_pos d.pos (k+1)) lo
  have h := log_lt_log (mul_pos (by norm_num) he) hi
  rw [log_mul (by norm_num) he.ne',log_pow,Nat.cast_add,Nat.cast_one] at l
  rw [log_mul (by norm_num) he.ne',log_pow] at h
  have upper : a * (log (1/ε) - log 2) ≤ (k+1 : ℝ)*log (Fintype.card D) := by
    rw [one_div,log_inv,← aeq]
    linarith [mul_le_mul_of_nonneg_left l ap]
  have lower : (k:ℝ)*log (Fintype.card D) ≤ a * (log (1/ε) - log 2) := by
    rw [one_div,log_inv,← aeq]
    linarith [mul_le_mul_of_nonneg_left h.le ap]
  have mp := lt_of_lt_of_le (pow_pos cp k) low
  have lm := log_le_log (pow_pos cp' k) (show (Fintype.card D:ℝ)^k ≤ M by exact_mod_cast low)
  have hm := log_le_log (by exact_mod_cast mp : (0:ℝ) < M)
    (show (M:ℝ) ≤ (Fintype.card D:ℝ)^(k+1) by exact_mod_cast high)
  rw [log_pow] at lm
  rw [log_pow,Nat.cast_add,Nat.cast_one] at hm
  change |log M / log 2 - a * (log (1/ε) / log 2)| ≤ log (Fintype.card D) / log 2 + a
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos two,div_le_iff₀ two,add_mul,
    div_mul_cancel₀ _ two.ne',abs_le]
  constructor <;> linarith [mul_nonneg ap two.le]

end
end SSM.Digits
#print axioms SSM.Digits.adjacent
#print axioms SSM.Digits.bit_rate
