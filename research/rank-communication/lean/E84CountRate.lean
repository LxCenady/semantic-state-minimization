import E84Types
import E84Risk
open Real Finset
noncomputable section
namespace E84
lemma lfac_succ (n : ℕ) :
    log (Nat.factorial (n+1)) = log ((n:ℝ)+1)+log (Nat.factorial n) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]

lemma increment {x : ℝ} (hx : 0 < x) :
    x*(log (x+1)-log x) ≤ 1 ∧ 1 ≤ (x+1)*(log (x+1)-log x) := by
  have hu : 0 < x+1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos hu hx)
  have g := log_le_sub_one_of_pos (div_pos hx hu)
  rw [log_div hu.ne' hx.ne'] at h
  rw [log_div hx.ne' hu.ne'] at g
  have h1 := mul_le_mul_of_nonneg_left h hx.le
  have h2 := mul_le_mul_of_nonneg_left g hu.le
  rw [mul_sub _ (_ / _),mul_div_cancel₀ _ hx.ne'] at h1
  rw [mul_sub _ (_ / _),mul_div_cancel₀ _ hu.ne'] at h2
  constructor <;> linarith

theorem log_fac_bounds (n : ℕ) :
    (n:ℝ)*log n-n ≤ log (Nat.factorial n) ∧
    log (Nat.factorial n) ≤ (n:ℝ)*log n-n+(1+log n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases he : n=0
    · subst n; norm_num
    have h := increment (show (0:ℝ)<n by exact_mod_cast (Nat.pos_of_ne_zero he))
    rw [lfac_succ,Nat.cast_succ]
    constructor <;> linarith only [h.1,h.2,ih.1,ih.2]

lemma log_pos_card {α : Type*} {s : Finset α} (h : s.Nonempty) :
    0 ≤ log s.card := log_nonneg (by exact_mod_cast h.card_pos)

theorem orbit_rate {n d m : ℕ} {f : Fin n → Fin d} {p : Fin d → ℝ}
    (hn : 0<n) (hp : ∀ j, 0 < p j) (h1 : ∑ j, p j = 1)
    (hm : ∀ j, mult f j ≤ m) (hw : ∀ j, (mult f j:ℝ) = n * p j) :
    (n:ℝ)*(∑ j,negMulLog (p j)) - (d:ℝ)*(1+log m) ≤ log (orbit f).card := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h := orbit_bound f
  rw [Fintype.card_fin] at h
  have hpos (a : ℕ) : (0:ℝ)<Nat.factorial a := by exact_mod_cast Nat.factorial_pos a
  have h1' := log_le_log (hpos n) (Nat.cast_le (α:=ℝ) |>.mpr h)
  rw [Nat.cast_mul,Nat.cast_prod,log_mul (prod_pos (fun _ _ => hpos _)).ne'
     (rpos (orbit_ne f)).ne',log_prod univ (fun i => (Nat.factorial (mult f i):ℝ)) (fun _ _ => (hpos _).ne')] at h1'
  have h2 : ∑ j,log (Nat.factorial (mult f j)) ≤
      ∑ j, (p j*((n:ℝ)*log n-n) - n*negMulLog (p j) + (1+log m)) := by
    refine sum_le_sum fun j _ => ?_
    have hpos' : (0:ℝ)<mult f j := by rw [hw];exact mul_pos hn' (hp j)
    have h3 := log_le_log hpos' (show (mult f j:ℝ)≤m by exact_mod_cast hm j)
    have h4 := (log_fac_bounds (mult f j)).2
    rw [hw,log_mul hn'.ne' (hp j).ne'] at h3 h4
    simp only [negMulLog_def]
    linarith only [h3,h4]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,h1,one_mul,sum_const,card_fin,nsmul_eq_mul] at h2
  linarith only [h1',h2,(log_fac_bounds n).1]

end E84
