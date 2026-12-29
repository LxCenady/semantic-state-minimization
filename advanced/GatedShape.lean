import Mathlib.Tactic

/-! The sorted digit set of Theorem 9 and its closure under one addressed
write and common decay. Sorting is used in proofs, never as private state. -/
namespace SSM.Gated
noncomputable section
open scoped Classical
open Finset
variable {d b m : ℕ}

/-- Minimizing the sum of position times digit sorts a finite vector
in descending order. Ties may be resolved arbitrarily. -/
theorem sortable (z : Fin d → ℕ) :
    ∃ σ : Equiv.Perm (Fin d), Antitone (z ∘ σ) := by
  let cost (σ : Equiv.Perm (Fin d)) (i : Fin d) := (i.val : ℝ) * (z (σ i) : ℝ)
  obtain ⟨σ,_,best⟩ := exists_min_image univ (fun σ => ∑ i, cost σ i)
    ⟨Equiv.refl _,mem_univ _⟩
  refine ⟨σ,?_⟩
  intro i j le
  change z (σ j) ≤ z (σ i)
  by_contra! h
  have lt : i < j := lt_of_le_of_ne le (by rintro rfl; exact lt_irrefl _ h)
  let τ := (Equiv.swap i j).trans σ
  have hbest := best τ (mem_univ _)
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨lt.ne',mem_univ _⟩
  have eq : ∑ k ∈ (univ.erase i).erase j, cost τ k =
      ∑ k ∈ (univ.erase i).erase j, cost σ k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨kj,ki⟩ := mem_erase.mp hk
    simp only [cost,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp ki).1 kj]
  rw [← sum_erase_add univ (cost σ) (mem_univ i),
      ← sum_erase_add univ (cost τ) (mem_univ i),
      ← sum_erase_add _ (cost σ) hj,← sum_erase_add _ (cost τ) hj,eq] at hbest
  have e1 : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from lt)
  have e2 : (z (σ i) : ℝ) < z (σ j) := by exact_mod_cast h
  simp only [cost,τ,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at hbest
  linarith [mul_pos (sub_pos.mpr e1) (sub_pos.mpr e2)]

def order (z : Fin d → ℕ) := (sortable z).choose

theorem descending (z : Fin d → ℕ) : Antitone (z ∘ order z) := (sortable z).choose_spec

/-- Direct sorted-coordinate definition, with ranks starting at zero. -/
def Fits (b m : ℕ) (z : Fin d → ℕ) :=
  ∀ j : Fin d, b^j.val * z (order z j) ≤ m

abbrev States (d b m : ℕ) := {z : Fin d → ℕ // Fits b m z}

def above (b m : ℕ) (z : Fin d → ℕ) (j : ℕ) :=
  univ.filter fun i => m < b^j * z i

theorem fits_iff (z : Fin d → ℕ) :
    Fits b m z ↔ ∀ j : ℕ, (above b m z j).card ≤ j := by
  constructor
  · intro h j
    by_cases hd : j < d
    · let k : Fin d := ⟨j,hd⟩
      suffices (above b m z j).card ≤ (Iio k).card by simpa [k] using this
      refine card_le_card_of_injOn (order z).symm ?_ (order z).symm.injective.injOn
      intro i hi
      rw [mem_Iio]
      by_contra! ge
      have eq : z i ≤ z (order z k) := by
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using descending z ge
      exact (not_lt_of_ge ((Nat.mul_le_mul_left _ eq).trans (h k))) (mem_filter.mp hi).2
    · exact (card_le_univ _).trans (by simpa using le_of_not_gt hd)
  · intro h j
    by_contra! gt
    have too : (Iic j).card ≤ (above b m z j.val).card := by
      refine card_le_card_of_injOn (order z) ?_ (order z).injective.injOn
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,gt.trans_le
        (Nat.mul_le_mul_left _ (descending z (mem_Iic.mp hi)))⟩
    rw [Fin.card_Iic] at too
    exact Nat.not_succ_le_self _ (too.trans (h j.val))

theorem Fits.bound {z : Fin d → ℕ} (h : Fits b m z) (i : Fin d) : z i ≤ m := by
  by_contra! gt
  have pos : 0 < (above b m z 0).card := card_pos.mpr ⟨i,by simp [above,gt]⟩
  exact (not_lt_of_ge ((fits_iff z).mp h 0)) pos

def finiteStates (d b m : ℕ) : Fintype (States d b m) :=
  Fintype.ofInjective (fun z i => (⟨z.val i,Nat.lt_succ_of_le (z.property.bound i)⟩ : Fin (m+1)))
    (by
      intro x y h
      exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

attribute [instance] finiteStates

/-- Give the selected address any legal digit and divide all others by b. -/
def replace (b : ℕ) (z : Fin d → ℕ) (i : Fin d) (v : ℕ) (k : Fin d) :=
  if k = i then v else z k / b

theorem Fits.replace_ok {z : Fin d → ℕ} (h : Fits b m z) (i : Fin d)
    {v : ℕ} (hv : v ≤ m) : Fits b m (replace b z i v) := by
  rw [fits_iff]
  intro j
  cases j with
  | zero =>
    have h0 (k : Fin d) : replace b z i v k ≤ m := by
      unfold replace
      split
      · exact hv
      · exact (Nat.div_le_self _ _).trans (h.bound k)
    have emp : above b m (replace b z i v) 0 = ∅ := by
      ext k
      simp [above,h0]
    simp [emp]
  | succ j =>
    have sub : above b m (replace b z i v) (j+1) ⊆ insert i (above b m z j) := by
      intro k hk
      by_cases e : k = i
      · exact mem_insert.mpr (Or.inl e)
      · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
        have gt := (mem_filter.mp hk).2
        rw [replace,if_neg e,pow_succ,mul_assoc] at gt
        exact gt.trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((fits_iff z).mp h j)))

end
end SSM.Gated

#print axioms SSM.Gated.fits_iff
#print axioms SSM.Gated.Fits.replace_ok
