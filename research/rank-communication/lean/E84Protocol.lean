import E84Finite
import E84Types
open Finset Equiv Real
noncomputable section
namespace E84

abbrev Ranking (n : ℕ) := Equiv.Perm (Fin n)

def atRank (n : ℕ) (i : ℕ) (σ : Ranking n) : ℕ :=
  if h : i<n then (σ ⟨i,h⟩).val else 0

def answer {n : ℕ} (t : ℕ) (σ : Ranking n) (i : Fin n) := decide ((σ i).val<t)

def Feasible (n S B : ℕ) := Can (atRank n) univ n n S B

variable {n N S B k w j : ℕ}

lemma pre_rank (n t : ℕ) : pre (bin (atRank n) t) n = answer t := by
  funext σ i
  simp [pre,bin,cut,atRank,i.isLt,answer]

lemma trivial_code (n S : ℕ) : Feasible n S n := by
  refine ⟨fun _ => ⟨0,by positivity⟩,fun a j _ => ?_⟩
  exact card_le_univ _ |>.trans (by simp [Fintype.card_fun])

def optimal (n S : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ b, Feasible n S b from ⟨n,trivial_code n S⟩)

lemma optimal_works (n S : ℕ) : Feasible n S (optimal n S) := by
  classical
  exact Nat.find_spec (show ∃ b, Feasible n S b from ⟨n,trivial_code n S⟩)

lemma optimal_le (h : Feasible n S B) : optimal n S ≤ B := by
  classical
  exact Nat.find_min' (show ∃ b, Feasible n S b from ⟨n,trivial_code n S⟩) h

theorem feasible_mono (h : n ≤ N) (hc : Feasible N S B) : Feasible n S B := by
  classical
  obtain ⟨z,hz⟩ := hc
  let e := Equiv.ofInjective (Fin.castLE h) (Fin.castLE_injective h)
  let extend : Ranking n → Ranking N := fun σ => σ.extendDomain e
  refine ⟨z ∘ extend,fun a t ht => ?_⟩
  have he := hz a t (ht.trans h)
  rw [pre_rank] at he ⊢
  refine le_trans (card_le_card_of_surjOn (fun u i => u (Fin.castLE h i)) ?_) he
  intro u hu
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hu
  refine ⟨answer t (extend σ),mem_image.mpr ⟨extend σ, mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hσ).2⟩, rfl⟩,?_⟩
  funext i
  have hcast : extend σ (Fin.castLE h i) = Fin.castLE h (σ i) :=
    σ.extendDomain_apply_image e i
  simp [answer,hcast]

def atLetter (n k : ℕ) (i : ℕ) (f : Fin n → Fin k) : ℕ :=
  if h : i<n then (f ⟨i,h⟩).val else 0

lemma pre_letter (t : ℕ) (f : Fin n → Fin k) :
    pre (bin (atLetter n k) t) n f = (fun i => decide ((f i).val<t)) := by
  funext i
  simp [pre,bin,cut,atLetter,i.isLt]

lemma coarse_code (hc : Feasible (k*w) S B) :
    Can (atLetter (k*w) k) (orbit (block k w)) (k*w) k S B := by
  classical
  obtain ⟨z,hz⟩ := hc
  have representative : ∀ f : Fin (k*w) → Fin k,
      ∃ σ : Ranking (k*w), f ∈ orbit (block k w) → block k w ∘ σ=f := by
    intro f
    by_cases hf : f ∈ orbit (block k w)
    · obtain ⟨σ,_,he⟩ := mem_image.mp hf
      exact ⟨σ,fun _ => he⟩
    exact ⟨Equiv.refl _,fun h => (hf h).elim⟩
  let rep : (Fin (k*w) → Fin k) → Ranking (k*w) := fun f => (representative f).choose
  refine ⟨z ∘ rep, fun a j hj => ?_⟩
  have e := hz a (j*w) (Nat.mul_le_mul_right w hj)
  rw [pre_rank] at e
  refine le_trans (card_le_card ?_) e
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  have h := (mem_filter.mp hf)
  refine mem_image.mpr ⟨rep f,mem_filter.mpr ⟨mem_univ _,h.2⟩,?_⟩
  rw [pre_letter]
  have hr : block k w ∘ rep f = f := (representative f).choose_spec h.1
  funext i
  change decide ((rep f i).val < j*w) = decide ((f i).val<j)
  simp only [← block_lt (rep f i) j,show block k w (rep f i) = f i from congrFun hr i]

lemma count_letter (f : Fin n → Fin k) (j : Fin k) :
    ((range n).filter (fun i => atLetter n k i f = j.val)).card = mult f j := by
  rw [card_filter,mult,card_filter,sum_fin_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  simp [atLetter,mem_range.mp hi,Fin.val_inj]

lemma letter_class (hk : 0<k) (hw : 0<w) :
    TypeClass (atLetter (k*w) k) (orbit (block k w)) (k*w) k (fun _ => (k:ℝ)⁻¹) := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨Nat.mul_pos hk hw,hk,fun _ _ => inv_pos.mpr hk',?_,?_,?_,?_⟩
  · rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ hk'.ne']
  · intro f _ i hi
    simp only [atLetter,dif_pos hi]
    exact Fin.isLt _
  · intro f hf j hj
    rw [count_letter f ⟨j,hj⟩,mult_orbit hf,mult_block,Nat.cast_mul]
    field_simp
  · intro f _ g _ h
    funext i
    have e := congrFun h i
    simpa only [pre,atLetter,dif_pos i.isLt,Fin.val_inj] using e

end E84
