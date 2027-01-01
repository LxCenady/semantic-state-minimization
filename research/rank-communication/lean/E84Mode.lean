import E84Orbit
import Mathlib.Data.Sym.Card
open Finset
noncomputable section
namespace E84
variable {n K : ℕ}

lemma peak (a b : ℕ) : a^b * a.factorial ≤ a^a * b.factorial := by
  rcases le_total a b with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc,mul_comm (a^m)]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_succ a) m)).trans Nat.factorial_mul_pow_le_factorial)
  · have he := Nat.factorial_mul_descFactorial (Nat.sub_le a b)
    rw [Nat.sub_sub_self h] at he
    have hm : a.factorial ≤ b.factorial*a^(a-b) := he ▸ Nat.mul_le_mul_left _
      (Nat.descFactorial_le_pow _ _)
    refine (Nat.mul_le_mul_left (a^b) hm).trans (le_of_eq ?_)
    rw [mul_comm b.factorial,← mul_assoc,← pow_add,Nat.add_sub_of_le h]

def wt (f x : Fin n → Fin K) := ∏ j, mult f j ^ mult x j
def den (x : Fin n → Fin K) := ∏ j, (mult x j).factorial

lemma shape_card (x : Fin n → Fin K) : (orbit x).card * den x = n.factorial := by
  simpa only [den,Fintype.card_fin] using orbit_exact x

lemma mode (f x : Fin n → Fin K) : (orbit x).card*wt f x ≤ (orbit f).card*wt f f := by
  have hd : 0<den f := prod_pos (fun _ _ => Nat.factorial_pos _)
  have hu : wt f x*den f ≤ wt f f*den x := by
    rw [wt,wt,den,den,← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => peak ..)
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (orbit x).card*(wt f x*den f) := by ring
    _ ≤ (orbit x).card*(wt f f*den x) := Nat.mul_le_mul_left _ hu
    _ = (orbit x).card*den x*wt f f := by ring
    _ = (orbit f).card*den f*wt f f := by rw [shape_card,shape_card]
    _ = _ := by ring

lemma mult_sum (x : Fin n → Fin K) : ∑ j,mult x j=n := by
  simpa only [mult,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,mul_one]
    using sum_fiberwise univ x (fun _ => (1:ℕ))

lemma wt_sum (f : Fin n → Fin K) : ∑ x, wt f x=n^n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (j : Fin K) => mult f j)
  have h1 : ∏ _i : Fin n, (∑ j,mult f j)=n^n := by simp [mult_sum]
  refine Eq.trans ?_ (h.symm.trans h1)
  refine sum_congr rfl (fun x _ => ?_)
  rw [← prod_fiberwise univ x (fun i => mult f (x i))]
  refine prod_congr rfl (fun j _ => ?_)
  have hu := prod_congr (s₁:=univ.filter fun i => x i=j) (s₂:=univ.filter fun i => x i=j)
    (f:=fun i => mult f (x i)) (g:=fun _ => mult f j)
    rfl (fun i hi => by dsimp;rw [(mem_filter.mp hi).2])
  rw [hu,prod_const]
  rfl

def bag (x : Fin n → Fin K) : Sym (Fin K) n := Sym.mk (univ.val.map x) (by simp)

lemma bag_count (x : Fin n → Fin K) (j : Fin K) : (bag x).toMultiset.count j=mult x j := by
  change Multiset.count j (Multiset.map x univ.val)=_
  rw [Multiset.count_map,← filter_val]
  change (univ.filter (fun a => j=x a)).card=_
  simp only [mult,eq_comm]

theorem type_mode (f : Fin n → Fin K) :
    n^n ≤ (K+n-1).choose n * (orbit f).card * wt f f := by
  have hs (b : Sym (Fin K) n) (hb : b ∈ univ.image bag) :
      ∑ x ∈ univ.filter (fun x => bag x=b), wt f x ≤ (orbit f).card*wt f f := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    have he (u) (hu : u ∈ univ.filter (fun y => bag y=bag x)) : ∀ j, mult u j=mult x j :=
      fun j => by rw [← bag_count,← bag_count,(mem_filter.mp hu).2]
    refine le_trans ?_ (mode f x)
    have hu : univ.filter (fun u => bag u=bag x) ⊆ orbit x :=
      fun u h => orbit_iff.mpr (he u h)
    refine le_trans (le_of_eq (sum_congr rfl
      (g:=fun _ => wt f x) (fun i hi => by unfold wt; simp only [he i hi]))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card hu)
  have h := sum_le_sum hs
  rw [sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem bag hx),wt_sum,
    sum_const,nsmul_eq_mul] at h
  have hu := card_le_univ (univ.image (bag (K:=K) (n:=n)))
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at hu
  rw [mul_assoc]
  exact h.trans (Nat.mul_le_mul_right _ hu)
end E84
