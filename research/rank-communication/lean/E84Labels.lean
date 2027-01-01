import E84Protocol
import E84Shape

/-! A rank block has w slots. Each slot chooses a nonnegative displacement.
The public label alphabet needs fewer than k+d+1 entries, including the tails. -/
open Real Finset Equiv
noncomputable section
namespace E84

abbrev Labels (k w d : ℕ) := Fin (k*w) → Fin (k+d)
abbrev Arrangement (k : ℕ) {w d : ℕ} (f : Fin w → Fin d) := Fin k → ↥(orbit f)
variable {k w d : ℕ} {f : Fin w → Fin d}

def column (k w : ℕ) (i : Fin (k*w)) : Fin w := (finProdFinEquiv.symm i).2
def off (σ : Ranking (k*w)) (a : Arrangement k f) (i : Fin (k*w)) :=
  (a (block k w (σ i))).val (column k w (σ i))
def label (σ : Ranking (k*w)) (a : Arrangement k f) : Labels k w d :=
  fun i => ⟨(block k w (σ i)).val + (off σ a i).val,
    Nat.add_lt_add (Fin.isLt _) (Fin.isLt _)⟩

def compatible (σ : Ranking (k*w)) (f : Fin w → Fin d) : Finset (Labels k w d) :=
  (univ : Finset (Arrangement k f)).image (label σ)

lemma label_injective (σ : Ranking (k*w)) :
    Function.Injective (label (f:=f) σ) := by
  intro a b h
  funext x
  apply Subtype.ext
  funext y
  let i := σ.symm (finProdFinEquiv (x,y))
  have he := congrArg Fin.val (congrFun h i)
  change (block k w (σ i)).val + (off σ a i).val =
    (block k w (σ i)).val + (off σ b i).val at he
  have hx : block k w (σ i) = x := by
    unfold i block
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have hy : column k w (σ i) = y := by
    unfold i column
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  apply Fin.ext
  simpa only [off,hx,hy] using Nat.add_left_cancel he

theorem card_compatible (σ : Ranking (k*w)) (f : Fin w → Fin d) :
    (compatible σ f).card = (orbit f).card ^ k := by
  rw [compatible,card_image_of_injective _ (label_injective σ),card_univ,
      Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

/-- Every offset contributing to a given label belongs to a single source row.
If such a row would be outside the rank universe, its contribution is zero. -/
lemma limited (σ : Ranking (k*w)) (a : Arrangement k f) (v : ℕ) (l : Fin d) :
    ((univ.filter fun i => off σ a i=l).filter fun i =>
      (label σ a i).val = v).card ≤ mult f l := by
  let I := (univ.filter fun i => off σ a i=l).filter fun i => (label σ a i).val = v
  rcases I.eq_empty_or_nonempty with he | ⟨u,hu⟩
  · change I.card ≤ _
    rw [he,card_empty]
    exact Nat.zero_le _
  let x := block k w (σ u)
  have hx : ∀ i ∈ I, block k w (σ i) = x := by
    intro i hi
    have heq := (mem_filter.mp hi).2.trans (mem_filter.mp hu).2.symm
    change (block k w (σ i)).val+(off σ a i).val =
      (block k w (σ u)).val+(off σ a u).val at heq
    rw [(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp (mem_filter.mp hu).1).2] at heq
    exact Fin.ext (Nat.add_right_cancel heq)
  rw [← mult_orbit (a x).property l,mult]
  apply card_le_card_of_injOn (fun i => column k w (σ i))
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← hx i hi]
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  · intro i hi j hj h
    apply σ.injective
    apply finProdFinEquiv.symm.injective
    exact Prod.ext ((hx i hi).trans (hx j hj).symm) h

theorem label_price (r : Shape d) (σ : Ranking (k*w)) (a : Arrangement k f)
    (hf : ∀ j, (mult f j:ℝ)=w*r.p j) (v : ℕ) (j : Fin d) :
    ∑ i, (if (label σ a i).val = v then r.charge j (off σ a i) else 0)
      ≤ (w:ℝ)*binEntropy (r.q j) := by
  rw [← sum_fiberwise univ (off σ a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (r.avg_price j) (Nat.cast_nonneg w))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_filter,← mul_assoc,← hf]
  have h : ∑ i ∈ ((univ.filter fun i => off σ a i=l).filter fun i =>
      (label σ a i).val = v), r.charge j (off σ a i) =
      ∑ _i ∈ ((univ.filter fun i => off σ a i=l).filter fun i =>
      (label σ a i).val = v), r.charge j l := by
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp (mem_filter.mp hi).1).2]
  rw [h,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast limited σ a v l) (r.price_pos _ _)
end E84
