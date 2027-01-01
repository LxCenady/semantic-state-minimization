import Ranks

/-! Counting lemmas for local ambiguity and joint memory. All averages are
uniform on a finite set. A point's mass is its fibre cardinality. -/
noncomputable section
open Finset Real
namespace FDBlock
variable {U V I : Type} [Fintype U]

def cell (f : U → V) (v : V) : Finset U := by classical exact univ.filter (fun a => f a = v)
@[simp] lemma mem_cell {f : U → V} {v : V} {x : U} : x ∈ cell f v ↔ f x = v := by
  classical simp [cell]
def mult (f : U → V) (x : U) : ℝ := (cell f (f x)).card
lemma mult_pos (f : U → V) (x : U) : 0 < mult f x := by
  unfold mult
  exact_mod_cast card_pos.mpr (show (cell f (f x)).Nonempty from ⟨x,by simp⟩)

lemma sub_mass {f : U → V} (s : Finset U)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y) : ∑ x ∈ s, (mult f x)⁻¹ ≤ 1 := by
  rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have he : ∀ y ∈ s, mult f y = mult f x := by
    intro y hy
    unfold mult
    rw [h y hy x hx]
  rw [sum_congr rfl (fun y hy => congrArg Inv.inv (he y hy)), sum_const,
    nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (mult_pos _ _)]
  exact Nat.cast_le.mpr (card_le_card fun y hy => mem_cell.mpr (h y hy x hx))

lemma menu [Fintype I] {f : U → V} (s : Finset U) (e : U → I)
    (h : ∀ x ∈ s, ∀ y ∈ s, e x = e y → f x = f y) :
    ∑ x ∈ s, (mult f x)⁻¹ ≤ Fintype.card I := by
  classical
  rw [← sum_fiberwise s e]
  apply le_trans (b := ∑ _i : I, (1 : ℝ)) _ (by simp)
  refine sum_le_sum fun i _ => sub_mass _ ?_
  intro x hx y hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨h3,h4⟩ := mem_filter.mp hy
  exact h x h1 y h3 (h2.trans h4.symm)

lemma by_cells [Fintype V] (f : U → V) (a : U → ℝ) {k : ℝ}
    (h : ∀ v, ∑ x ∈ cell f v, a x ≤ (cell f v).card * k) :
    ∑ x, a x ≤ Fintype.card U * k := by
  classical
  calc
    _ = ∑ v, ∑ x ∈ cell f v, a x := (sum_fiberwise univ f a).symm
    _ ≤ ∑ v, ∑ _x ∈ cell f v, k :=
      sum_le_sum (fun v _ => by simpa using h v)
    _ = _ := by unfold cell; rw [sum_fiberwise univ f (fun _ => k)]; simp

lemma log_bound [Nonempty U] (a : U → ℝ) (hp : ∀ x, 0 < a x)
    {k : ℝ} (hk : 0 < k) (hs : ∑ x, a x ≤ Fintype.card U * k) :
    mean (fun x => log (a x)) ≤ log k := by
  have ha (x : U) : log (a x) ≤ a x / k - 1 + log k := by
    have hh := log_le_sub_one_of_pos (div_pos (hp x) hk)
    rw [log_div (hp x).ne' hk.ne'] at hh
    linarith
  have hu : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [mean, div_le_iff₀ hu]
  apply le_trans (sum_le_sum fun x _ => ha x)
  rw [sum_add_distrib,sum_sub_distrib,← sum_div]
  simp only [sum_const, nsmul_eq_mul, card_univ, mul_one]
  linarith [(div_le_iff₀ hk).mpr hs]

lemma mean_sub (a b : U → ℝ) :
    mean (fun u => a u - b u) = mean a - mean b := by simp [mean,sum_sub_distrib,sub_div]

lemma mean_equiv {T : Type} [Fintype T] (e : U ≃ T) (a : T → ℝ) :
    mean (fun x => a (e x)) = mean a := by rw [mean,mean,Equiv.sum_comp,Fintype.card_congr e]

lemma mean_prod [Fintype V] (a : U × V → ℝ) :
    mean a = mean (fun x => mean (fun y => a (x,y))) := by
  simp only [mean,Fintype.sum_prod_type,← sum_div,Fintype.card_prod,Nat.cast_mul]
  ring

end FDBlock
