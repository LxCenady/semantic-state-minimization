import Symmetry
noncomputable section
open Finset Real
namespace FDBlock
variable {U V S I D K J : Type} [Fintype U] [Nonempty U]

theorem mass_code [Fintype S] [Nonempty S] (f : U → V) (d : U → S)
    (h : ∀ x y, d x = d y → f x = f y) :
    log (Fintype.card U) ≤ log (Fintype.card S) + mean (fun x => log (mult f x)) := by
  have hu : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hh := log_bound (fun x => (mult f x)⁻¹) (fun x => inv_pos.mpr (mult_pos f x))
    (show 0 < (Fintype.card S : ℝ) / Fintype.card U by positivity)
    (by rw [mul_div_cancel₀ _ hu.ne']; exact menu univ d (fun x _ y _ => h x y))
  simp only [log_inv,log_div (by positivity : (Fintype.card S : ℝ) ≠ 0) hu.ne'] at hh
  simp only [mean,sum_neg_distrib,neg_div] at hh ⊢
  linarith

variable [Fintype K] [DecidableEq K]
lemma mean_coord (k : K) (a : U → ℝ) : mean (fun x : K → U => a (x k)) = mean a := by
  classical
  let e := Equiv.piSplitAt k (fun _ => U)
  rw [show mean (fun x : K → U => a (x k)) = mean (fun x : U × ({l : K // l ≠ k} → U) => a x.1)
    from mean_equiv e (fun x => a x.1),mean_prod]
  simp [mean_const]

omit [Nonempty U] in
lemma mult_product (f : U → V) (x : K → U) :
    mult (fun y : K → U => fun k => f (y k)) x = ∏ k, mult f (x k) := by
  classical
  have he : cell (fun y : K → U => fun k => f (y k)) (fun k => f (x k)) =
      Fintype.piFinset (fun k => cell f (f (x k))) := by
    ext y
    simp only [mem_cell, Fintype.mem_piFinset, funext_iff]
  simp only [mult, he,Fintype.card_piFinset,Nat.cast_prod]

lemma mean_product (f : U → V) :
    mean (fun x : K → U => log (mult (fun y : K → U => fun k => f (y k)) x)) =
      Fintype.card K * mean (fun x => log (mult f x)) := by
  simp only [mult_product, log_prod _ _ (fun _ _ => (mult_pos f _).ne')]
  rw [mean_sum (fun k (x : K → U) => log (mult f (x k)))]
  simp only [mean_coord (U := U) _ (fun x => log (mult f x)),sum_const,card_univ,nsmul_eq_mul]

/-- D is shared across every position. A hypothetical response e is charged
one time per position here and then cancelled algebraically. -/
theorem direct_sum [Fintype D] [Nonempty D] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (z : U → S) (j : U → J)
    (d : (K → U) → D) (e : (K → U) → K → I)
    (h : ∀ x y, d x = d y → ∀ k, j (x k) = j (y k) → e x k = e y k → z (x k) = z (y k)) :
    Fintype.card K * (log (Fintype.card U) - log (Fintype.card J) -
      log (Fintype.card I) - mean (fun x => log (ambiguity z j x))) ≤ log (Fintype.card D) := by
  classical
  let p (x : U) := (z x,j x)
  let enc (x : K → U) := (d x,fun k => (j (x k),e x k))
  have hc := mass_code (fun x : K → U => fun k => p (x k)) enc (by
    intro x y he
    funext k
    have hk := congrFun (congrArg Prod.snd he) k
    exact Prod.ext (h x y (congrArg Prod.fst he) k (congrArg Prod.fst hk)
      (congrArg Prod.snd hk)) (congrArg Prod.fst hk))
  rw [mean_product p,Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_prod,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity)] at hc
  unfold p at hc
  unfold ambiguity
  linarith

#print axioms direct_sum
end FDBlock
