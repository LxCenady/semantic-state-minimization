import E84Base
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
open Finset Equiv
noncomputable section
namespace E84

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {d s k w : ℕ}

def mult (p : α → β) (j : β) : ℕ :=
  (univ.filter fun i => p i=j).card

def orbit (p : α → β) : Finset (α → β) :=
  univ.image (fun σ : Perm α => p ∘ σ)

omit [DecidableEq α] [Fintype β] in
lemma mult_perm (p : α → β) (σ : Perm α) (j : β) : mult (p ∘ σ) j = mult p j := by
  simp only [mult,card_filter,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if p i=j then 1 else 0)

omit [Fintype β] in
lemma mult_orbit {p f : α → β} (h : f ∈ orbit p) (j : β) : mult f j = mult p j := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  exact mult_perm p σ j

omit [Fintype β] in
lemma orbit_ne (p : α → β) : (orbit p).Nonempty :=
  univ_nonempty.image _

lemma fiber_bound (p : α → β) {g : α → β} (hg : g ∈ orbit p) :
    (univ.filter fun σ : Perm α => p ∘ σ = g).card ≤
      ∏ b, (mult p b).factorial := by
  obtain ⟨τ,_,rfl⟩ := mem_image.mp hg
  let S := univ.filter fun σ : Perm α => p ∘ σ = p ∘ τ
  let W := fun b => {i // p i=b}
  let flip (σ : S) : Perm α := τ.symm.trans σ.val
  have hf (σ : S) (i : α) : p (flip σ i) = p i := by
    have h := congrFun (mem_filter.mp σ.property).2 (τ.symm i)
    simpa [Function.comp_apply,flip] using h
  let enc : S → ∀ b, Perm (W b) := fun σ b =>
    (flip σ).subtypePerm (p:=fun i => p i=b) (fun i => by simp only [hf])
  have hi : Function.Injective enc := by
    intro x y he
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := congrArg (fun f : Perm (W (p (τ i))) => (f ⟨τ i,rfl⟩).val) (congrFun he (p (τ i)))
    change x.val (τ.symm (τ i))=y.val (τ.symm (τ i)) at h
    simpa using h
  have h := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_coe,Fintype.card_pi] at h
  simpa only [Fintype.card_perm,W,Fintype.card_subtype,mult] using h

theorem orbit_bound (p : α → β) :
    (Fintype.card α).factorial ≤ (∏ b, (mult p b).factorial) * (orbit p).card := by
  have h := card_le_mul_card_image_of_maps_to (s:=univ) (t:=orbit p)
    (f:=fun σ : Perm α => p ∘ σ)
    (fun σ hσ => mem_image_of_mem _ hσ) _ (fun _ hg => fiber_bound p hg)
  simpa only [card_univ,Fintype.card_perm] using h

lemma mult_sigma (r : Fin d → ℕ) (e : Fin s ≃ Σ j, Fin (r j)) (j : Fin d) :
    mult (fun i => (e i).1) j = r j := by
  rw [mult,card_filter,Equiv.sum_comp e (fun x => if x.1=j then 1 else 0)]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single j]
  · simp
  · intro z _ h
    simp [h]
  · simp

lemma histogram_exists {r : Fin d → ℕ} (h : ∑ j,r j = s) :
    ∃ p : Fin s → Fin d, ∀ j, mult p j = r j := by
  have hc : Fintype.card (Σ j, Fin (r j)) = s := by simpa [Fintype.card_sigma] using h
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i).1,mult_sigma r e⟩

def block (k w : ℕ) (i : Fin (k*w)) : Fin k := (finProdFinEquiv.symm i).1

lemma mult_block (j : Fin k) : mult (block k w) j = w := by
  rw [mult,card_filter]
  have h := Equiv.sum_comp (finProdFinEquiv (m:=k) (n:=w)).symm
    (fun x => if x.1=j then 1 else 0)
  refine h.trans ?_
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · simp
  · intro z _ h
    simp [h]
  · simp

lemma block_lt (i : Fin (k*w)) (j : ℕ) :
    (block k w i).val < j ↔ i.val < j*w := by
  let x := finProdFinEquiv.symm i
  have h : i.val = x.2.val + w*x.1.val := by
    change i.val = (finProdFinEquiv x).val
    exact (congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)).symm
  change x.1.val < j ↔ _
  rw [h,mul_comm j w]
  have hw := x.2.isLt
  constructor
  · intro e
    have e' := Nat.mul_le_mul_left w e
    rw [Nat.mul_succ] at e'
    omega
  · intro e
    exact Nat.lt_of_not_ge fun hge => (Nat.not_lt_of_le (Nat.mul_le_mul_left w hge))
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) e)

end E84
