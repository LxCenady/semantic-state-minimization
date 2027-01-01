import Select
noncomputable section
open Finset Real
namespace FDBlock

def factor (s t : ℕ) : ℝ := 2 * ((s : ℝ) + t + 1)
def overhead (s t : ℕ) : ℝ := (exp 1 + 1) * (factor s t + 1)

lemma overhead_pos (s t : ℕ) : 0 < overhead s t := by unfold overhead factor; positivity

lemma room (s t m : ℕ) (hm : 0 < m) :
    (s : ℝ)^m + (t : ℝ)^m < exp (m * factor s t) := by
  let a := (s : ℝ) + t + 1
  have ha : 0 < a := by unfold a; positivity
  have hs : (s : ℝ) ≤ a := by unfold a; linarith [(Nat.cast_nonneg (α := ℝ) t)]
  have ht : (t : ℝ) ≤ a := by unfold a; linarith [(Nat.cast_nonneg (α := ℝ) s)]
  rw [exp_nat_mul]
  calc
    _ ≤ a^m + a^m := add_le_add (pow_le_pow_left₀ (by positivity) hs _)
      (pow_le_pow_left₀ (by positivity) ht _)
    _ ≤ (2 * a)^m := by
      rw [← two_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hm.ne') (by positivity)
    _ < _ := pow_lt_pow_left₀ (by
      change factor s t < _
      linarith [add_one_le_exp (factor s t)]) (by positivity) hm.ne'

lemma limit_le {w : ℝ} (s t m : ℕ) (hm : 0 < m) (hw : 1 ≤ w) :
    limit (m * factor s t) w ≤ overhead s t * m * w := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := one_le_mul_of_one_le_of_one_le h1 hw
  have ha : 0 ≤ (m : ℝ) * factor s t := by unfold factor; positivity
  have h3 := mul_le_mul_of_nonneg_left hw ha
  unfold overhead limit
  linarith [mul_le_mul_of_nonneg_left h2 (exp_pos 1).le]

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq V]
def box {m : ℕ} (F : I → Finset V) (i : Fin m → I) : Finset (Fin m → V) :=
  Fintype.piFinset fun k => F (i k)
def together {m : ℕ} (E : J → I → Prop) (j : Fin m → J) (i : Fin m → I) := ∀ k, E (j k) (i k)

/-- Product families require only a linear overhead outside the exponential. -/
theorem tensor (F : I → Finset V) (E : J → I → Prop) (w : J → V → ℝ)
    {W : ℝ} (hW : 1 ≤ W) (hf : ∀ i, (F i).Nonempty)
    (hw : ∀ j v, 0 ≤ w j v) (hs : ∀ j, ∑ v, w j v ≤ W)
    (h : ∀ j i, E j i → ∀ v ∈ F i, 1 ≤ (F i).card * w j v)
    (m : ℕ) (hm : 0 < m) :
    ∃ p : (Fin m → I) → (Fin m → V), (∀ i k, p i k ∈ F (i k)) ∧
      ∀ j, ((outputs p (together E) j).card : ℝ) ≤
        overhead (Fintype.card I) (Fintype.card J) * m * W^m := by
  classical
  let P (j : Fin m → J) (v : Fin m → V) := ∏ k, w (j k) (v k)
  have hs' (j : Fin m → J) : ∑ v, P j v ≤ W^m := by
    unfold P
    rw [← Fintype.prod_sum (fun k x => w (j k) x)]
    apply le_trans (prod_le_prod (fun k _ => sum_nonneg fun v _ => hw (j k) v)
      (fun k _ => hs (j k)))
    simp
  have h' (j : Fin m → J) i (e : together E j i) (v) (hv : v ∈ box F i) :
      1 ≤ ((box F i).card : ℝ) * P j v := by
    simp only [box, P, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
    apply le_trans (b := ∏ _k : Fin m, (1 : ℝ)) (by simp)
    exact prod_le_prod (fun _ _ => zero_le_one)
      (fun k _ => h (j k) (i k) (e k) _ (Fintype.mem_piFinset.mp hv k))
  have ha (i : Fin m → I) : (box F i).Nonempty := by
    choose f hmem using hf
    exact ⟨fun k => f (i k), Fintype.mem_piFinset.mpr fun k => hmem _⟩
  have hsize : (Fintype.card (Fin m → I) : ℝ) + Fintype.card (Fin m → J) <
      exp (m * factor (Fintype.card I) (Fintype.card J)) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      room (Fintype.card I) (Fintype.card J) m hm
  obtain ⟨p,hp,hd⟩ := select_table (box F) (together E) P (by unfold factor; positivity)
    hsize ha (fun j v => prod_nonneg fun k _ => hw _ _) hs' h'
  exact ⟨p, fun i => Fintype.mem_piFinset.mp (hp i),
    fun j => (hd j).trans (limit_le _ _ m hm (one_le_pow₀ hW))⟩

#print axioms tensor
end FDBlock
