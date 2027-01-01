import E84Delay
import E84Ratio
import Mathlib.Data.Fin.Tuple.Sort

/-! A stronger reference class. A *single*, arbitrary public function maps
rank to one of m symbols. It is applied separately to every occurrence.
Neither the classifier nor its fibers are required to be monotone. -/
open Finset
noncomputable section
namespace E84.Color

variable {n m t : ℕ} {f z : Fin n → Fin m}

def tag (f : Fin n → Fin m) (t : ℕ) (i : Fin n) := (f i,decide (i.val<t))
def hits (f : Fin n → Fin m) (t : ℕ) (j : Fin m) := mult (tag f t) (j,true)
def split (f : Fin n → Fin m) (t : ℕ) (j : Fin m) := (mult f j).choose (hits f t j)
def S (f z : Fin n → Fin m) := univ.filter fun σ : Ranking n => f ∘ σ=z
def outputs (f z : Fin n → Fin m) (t : ℕ) := (S f z).image (answer t)

lemma sum_tag (f : Fin n → Fin m) (t : ℕ) (j : Fin m) :
    hits f t j + mult (tag f t) (j,false) = mult f j := by
  have h := sum_card_fiberwise_eq_card_filter (univ.filter fun i => f i=j)
    (univ : Finset Bool) (fun i : Fin n => decide (i.val<t))
  simp only [mem_univ,and_true,Fintype.sum_bool,filter_filter] at h
  simpa only [hits,mult,tag,Prod.mk.injEq] using h

lemma hit_le (f : Fin n → Fin m) (t : ℕ) (j : Fin m) : hits f t j ≤ mult f j :=
  by have := sum_tag f t j; omega

lemma split_pos (f : Fin n → Fin m) (t : ℕ) (j : Fin m) : 0<split f t j :=
  Nat.choose_pos (hit_le ..)

def factor (f : Fin n → Fin m) (t : ℕ) :=
  ∏ p : Fin m × Bool,(mult (tag f t) p).factorial

lemma split_factor (f : Fin n → Fin m) (t : ℕ) :
    (∏ j,split f t j)*factor f t = den f := by
  rw [factor,Fintype.prod_prod_type,den,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Fintype.prod_bool]
  have he := Nat.choose_mul_factorial_mul_factorial (hit_le f t j)
  rw [show mult f j - hits f t j = mult (tag f t) (j,false) by
    have := sum_tag f t j;omega,mul_assoc] at he
  exact he

lemma tag_map (f z : Fin n → Fin m) (t : ℕ) (σ : Ranking n) (y : Fin n → Bool) :
    tag f t ∘ σ = (fun i => (z i,y i)) ↔ f ∘ σ = z ∧ answer t σ=y := by
  simp only [funext_iff,tag,Function.comp_apply,answer,Prod.mk.injEq,forall_and]

lemma single_output {y : Fin n → Bool} (hy : y ∈ outputs f z t) :
    ((S f z).filter fun σ => answer t σ=y).card = factor f t := by
  let u := fun i => (z i,y i)
  have hu : u ∈ orbit (tag f t) := by
    obtain ⟨σ,hσ,he⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨σ,mem_univ _,(tag_map ..).mpr ⟨(mem_filter.mp hσ).2,he⟩⟩
  have eq : ((S f z).filter fun σ => answer t σ=y) =
      univ.filter (fun σ : Ranking n => tag f t ∘ σ=u) := by
    ext σ
    simp only [S,mem_filter,mem_univ,true_and,u,tag_map]
  rw [eq]
  exact fiber_exact _ hu

/-- Independent permutations inside the different color classes.
For a non-contiguous labeling there can be more than one open class. -/
theorem answer_count (hz : z ∈ orbit f) (t : ℕ) :
    (outputs f z t).card = ∏ j,split f t j := by
  apply Nat.eq_of_mul_eq_mul_right (show 0<factor f t from prod_pos fun _ _ => Nat.factorial_pos _)
  rw [split_factor]
  have h := card_eq_sum_card_image (answer t) (S f z)
  rw [show (S f z).card=den f from fiber_exact _ hz] at h
  change den f = ∑ y ∈ outputs f z t, ((S f z).filter fun σ => answer t σ=y).card at h
  rw [sum_congr rfl (fun y hy => single_output hy),sum_const,smul_eq_mul] at h
  exact h.symm

end E84.Color
