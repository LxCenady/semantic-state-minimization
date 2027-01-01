import E84Protocol

/-! An auxiliary inequality for arbitrary injective words on a uniform
alphabet. Unlike the fixed-type bound, no row histogram is given. -/
open Finset Real
noncomputable section
namespace E84.Sparse

variable {α : Type*} {K n : ℕ} {s : Finset α} {X : ℕ → α → ℕ}

lemma uniform_sum {t : ℝ} (ht : 0 < t) (hk : 0 < K)
    (hx : ∀ x ∈ s, ∀ i < n, X i x < K) (hi : Set.InjOn (pre X n) ↑s) :
    (s.card:ℝ)*n*(log κ + log t + 1) + s.card*log s.card +
       (s.card:ℝ)*n*log (1/(K:ℝ)) ≤
    t*(grid K (fun _ => 1/(K:ℝ)) (bill s X n) +
       (s.card:ℝ)*n*(1/(K:ℝ)/(2*log 2))) := by
  let p : ℕ → ℝ := fun _ => 1/(K:ℝ)
  have hp : ∀ j < K, 0 < p j := fun j _ => by dsimp [p];positivity
  have hr := sum_le_sum (s:=range n) (fun i hi' =>
    row (X:=X) (i:=i) (fun x h => hx x h i (mem_range.mp hi')) hp ht)
  simp only [p,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] at hr
  rw [full_steps X hi] at hr
  rw [bill_fun,grid_sum K p (range n) (fun i j => ∑ x ∈ s, step s (bin X j) i x / log 2)]
  simp_rw [show ∀ i, grid K p (fun j => ∑ x ∈ s, step s (bin X j) i x / log 2) =
      ∑ y ∈ s, grid K p (fun j => step s (bin X j) i y / log 2) from
    fun i => grid_sum K p s (fun y j => step s (bin X j) i y / log 2)]
  dsimp only [p]
  linarith only [hr]
where
  bill_fun : bill s X n = fun j => ∑ i ∈ range n, ∑ x ∈ s, step s (bin X j) i x / log 2 := rfl

lemma uniform_read (hs : s.Nonempty) (hk : 0<K) {M : ℕ}
    (h : ∀ j ≤ K, (s.image (pre (bin X j) n)).card ≤ M) :
    grid K (fun _ => 1/(K:ℝ)) (bill s X n) ≤ (s.card:ℝ)*log M/log 2 := by
  have hr : (0:ℝ)<K := by exact_mod_cast hk
  let a := (s.card:ℝ)*log M/log 2
  have eq : grid K (fun _ => 1/(K:ℝ)) (fun _ => a) = a := by
    simp only [grid,sum_const,nsmul_eq_mul,card_range]
    field_simp
  refine le_trans ?_ eq.le
  refine grid_mono (fun _ _ => by positivity) (fun j hj => ?_)
  have hm := rpos (hs.image (pre (bin X j) n))
  exact (read_steps hs (bin X j) n).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_log hm (by exact_mod_cast h j hj)) (rpos hs).le) ltwo.le)

theorem uniform_bound (hs : s.Nonempty) (hn : 0<n) (hk : 0<K)
    (hx : ∀ x ∈ s, ∀ i < n, X i x < K) (hi : Set.InjOn (pre X n) ↑s)
    {M : ℕ} (h : ∀ j ≤ K, (s.image (pre (bin X j) n)).card ≤ M) :
    κ * exp (log s.card / n) / K ≤
      log M / log 2 / n + 1/(K:ℝ)/(2*log 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have ht : ∀ t : ℝ, 0<t →
      log κ + log t + 1 + log s.card / n + log (1/(K:ℝ)) ≤
      t*(log M/log 2/n + 1/(K:ℝ)/(2*log 2)) := by
    intro t hp
    apply le_of_mul_le_mul_left _ (mul_pos (rpos hs) hn')
    rw [mul_add,mul_add,mul_assoc _ (n:ℝ) (log _ / _),mul_div_cancel₀ _ hn'.ne']
    apply (uniform_sum hp hk hx hi).trans
    rw [mul_left_comm _ t]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    rw [mul_assoc (s.card:ℝ) (n:ℝ),mul_div_cancel₀ _ hn'.ne',← mul_div_assoc]
    exact uniform_read hs hk h
  let u := log s.card / n + log (1/(K:ℝ))
  have e := ht _ (exp_pos (-(log κ+u)))
  rw [log_exp,exp_neg,exp_add,exp_log kappa_pos,inv_mul_eq_div] at e
  have eq : κ * exp (log s.card / n) / K = κ * exp u := by
    rw [show u = _ from rfl,exp_add,exp_log (by positivity : 0<(1/(K:ℝ)))]
    ring
  rw [eq]
  apply (one_le_div (mul_pos kappa_pos (exp_pos u))).mp
  dsimp only [u] at e ⊢
  linarith only [e]
end E84.Sparse
