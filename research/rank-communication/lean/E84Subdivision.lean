import E84Shape
import Mathlib.Data.Fin.Tuple.Sort
open Real Finset
noncomputable section
namespace E84.Grid
variable {K d : ℕ}

/-- Refine coarse cells into an ordered alphabet of rational atoms. -/
structure Split (K d : ℕ) where
  l : Fin K → ℕ
  j : Fin d → Fin K
  hk : 0<K
  hl : ∀ i,0<l i
  mono : Monotone j
  push : ∀ f : Fin K → ℝ, ∑ i,f (j i) = ∑ i,(l i:ℝ)*f i

lemma split_exists {l : Fin K → ℕ} (hk : 0<K) (hl : ∀ i,0<l i) :
    ∃ d, ∃ r : Split K d,r.l=l := by
  let X := Σ i,Fin (l i)
  let e := (Fintype.equivFin X).symm
  let m := fun i => (e i).1
  let u := Tuple.sort m
  refine ⟨Fintype.card X,⟨l,m ∘ u,hk,hl,Tuple.monotone_sort m,?_⟩,rfl⟩
  intro f
  have hu := Equiv.sum_comp u (fun i => f (m i))
  have he := Equiv.sum_comp e (fun x => f x.1)
  refine hu.trans (he.trans ?_)
  simp [X,Fintype.sum_sigma]

namespace Split
def mass (r : Split K d) (i : Fin K) := ((K:ℝ)*r.l i)⁻¹
def p (r : Split K d) (i : Fin d) := r.mass (r.j i)
lemma Kpos (r : Split K d) : (0:ℝ)<K := by exact_mod_cast r.hk
lemma Lpos (r : Split K d) (i : Fin K) : (0:ℝ)<r.l i := by exact_mod_cast r.hl i
lemma positive (r : Split K d) (i : Fin d) : 0<r.p i :=
  inv_pos.mpr (mul_pos r.Kpos (r.Lpos _))
lemma normalized (r : Split K d) (i : Fin K) : (r.l i:ℝ)*r.mass i = (K:ℝ)⁻¹ := by
  have hk := r.Kpos
  have hl := r.Lpos i
  unfold mass
  field_simp
  ring

lemma norm (r : Split K d) : ∑ i,r.p i = 1 := by
  unfold p
  rw [r.push r.mass]
  simp [r.normalized,r.Kpos.ne',r.hk.ne']

lemma weight (r : Split K d) (s : Finset (Fin K)) :
    (∑ i, if r.j i ∈ s then r.p i else 0) = (s.card:ℝ)/K := by
  refine (r.push (fun i => if i ∈ s then r.mass i else 0)).trans ?_
  simp only [mul_ite,mul_zero,r.normalized,← sum_filter]
  simp [div_eq_mul_inv]

def denom (r : Split K d) := K * ∏ i,r.l i
def num (r : Split K d) (i : Fin d) := ∏ j ∈ univ.erase (r.j i),r.l j

lemma den (r : Split K d) : 0<r.denom := Nat.mul_pos r.hk (prod_pos (fun i _ => r.hl i))

lemma realized (r : Split K d) (i : Fin d) : (r.num i:ℝ) = r.denom*r.p i := by
  have h : r.denom=K*(r.num i*r.l (r.j i)) :=
    congrArg (K*·) (prod_erase_mul univ r.l (mem_univ (r.j i))).symm
  have hk := r.Kpos
  have hl := r.Lpos (r.j i)
  rw [h,Nat.cast_mul,Nat.cast_mul,p,mass]
  field_simp
  ring

lemma before (r : Split K d) (b : Fin d) :
    (∑ i, if i≤b then r.p i else 0) ≤ ((r.j b).val+1:ℝ)/K := by
  refine le_trans ?_ (le_of_eq ((r.weight (Iic (r.j b))).trans ?_))
  · refine sum_le_sum (fun i _ => ?_)
    by_cases h : i≤b
    · simp [h,r.mono h]
    simp only [if_neg h]
    split_ifs <;> first | exact le_rfl | exact (r.positive i).le
  · rw [Fin.card_Iic,Nat.cast_add,Nat.cast_one]

lemma after (r : Split K d) (b : Fin d) :
    (∑ i, if b ≤ i then r.p i else 0) ≤ ((K:ℝ)-(r.j b).val)/K := by
  refine le_trans ?_ (le_of_eq ((r.weight (Ici (r.j b))).trans ?_))
  · refine sum_le_sum (fun i _ => ?_)
    by_cases h : b ≤ i
    · simp [h,r.mono h]
    simp only [if_neg h]
    split_ifs <;> first | exact le_rfl | exact (r.positive i).le
  · rw [Fin.card_Ici,Nat.cast_sub (r.j b).isLt.le]
end Split
end E84.Grid
