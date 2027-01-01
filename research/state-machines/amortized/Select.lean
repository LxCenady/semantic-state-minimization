import Ranks
noncomputable section
open Finset Real
namespace FDBlock
variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J] [DecidableEq V]

def outputs (p : I → V) (E : J → I → Prop) (j : J) : Finset V := by
  classical exact (univ.filter (E j)).image p

omit [Fintype V] [Fintype J] in
lemma output_mem {p : I → V} {E : J → I → Prop} {j : J} {v : V} :
    v ∈ outputs p E j ↔ ∃ i, E j i ∧ p i = v := by
  classical simp [outputs]

def limit (L W : ℝ) := exp 1 * (L * W + 1) + L

/-- A single table serves all rows at once, with a finite probability space. -/
theorem select_table (F : I → Finset V) (E : J → I → Prop) (w : J → V → ℝ)
    {W L : ℝ} (hL : 0 ≤ L) (size : (Fintype.card I : ℝ) + Fintype.card J < exp L)
    (hf : ∀ i, (F i).Nonempty) (hw : ∀ j v, 0 ≤ w j v) (hs : ∀ j, ∑ v, w j v ≤ W)
    (h : ∀ j i, E j i → ∀ v ∈ F i, 1 ≤ (F i).card * w j v) :
    ∃ p : I → V, (∀ i, p i ∈ F i) ∧ ∀ j, ((outputs p E j).card : ℝ) ≤ limit L W := by
  classical
  let M := Fintype.card V + 1
  letI : NeZero M := ⟨by unfold M; omega⟩
  let fail (i : I) := misses (M := M) (F i) L
  let cost (j : J) (d : V → Fin M) := exp (-limit L W) * exp ((marks (w j) L d).card : ℝ)
  have hc (j : J) : mean (cost j) ≤ exp (-L) := by
    unfold cost
    rw [mean_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (mean_marks hL (Nat.le_succ _) (w j) (hw j) (hs j))
      (exp_pos _).le)
    rw [← exp_add, limit, exp_le_exp]
    linarith
  let total (d : V → Fin M) := (∑ i, fail i d) + ∑ j, cost j d
  have ht : mean total < 1 := by
    unfold total
    rw [mean_add, mean_sum fail, mean_sum cost]
    apply lt_of_le_of_lt (add_le_add (sum_le_sum fun i _ => mean_miss (M := M) (hf i) L)
      (sum_le_sum fun j _ => hc j))
    simp only [sum_const, card_univ, nsmul_eq_mul, ← add_mul, exp_neg, ← div_eq_mul_inv]
    rw [← add_div]
    exact (div_lt_one (exp_pos _)).mpr size
  obtain ⟨d, hd⟩ : ∃ d, total d < 1 := by
    apply Classical.byContradiction
    intro hn
    have hh (a) : 1 ≤ total a := le_of_not_gt (fun hh => hn ⟨a, hh⟩)
    exact (not_le.mpr ht) ((mean_const 1).symm.trans_le (mean_le hh))
  have hfn (i : I) : 0 ≤ fail i d := by
    unfold fail misses
    apply prod_nonneg
    intros
    unfold noHit
    split_ifs <;> norm_num
  have hcn (j : J) : 0 ≤ cost j d := by unfold cost; positivity
  have found (i : I) : ∃ v ∈ F i, early (L / (F i).card) (d v) := by
    apply Classical.byContradiction
    intro hn
    have ht' : fail i d < 1 := lt_of_le_of_lt
      ((single_le_sum (fun k _ => hfn k) (mem_univ i)).trans
        (le_add_of_nonneg_right (sum_nonneg fun j _ => hcn j))) hd
    have h1 : fail i d = 1 := by
      apply prod_eq_one
      intro v _
      split
      · next hv => exact if_neg (fun h => hn ⟨v,hv,h⟩)
      · rfl
    exact ht'.ne h1
  choose p hp he using found
  refine ⟨p,hp,fun j => ?_⟩
  have hmark : outputs p E j ⊆ marks (w j) L d := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := output_mem.mp hv
    refine mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (he i) ?_⟩
    have hp' : (0 : ℝ) < (F i).card := by exact_mod_cast (hf i).card_pos
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hp', mul_assoc, mul_comm (w _ _)]
    exact le_mul_of_one_le_right hL (h j i hi _ (hp i))
  have ht' : cost j d < 1 := lt_of_le_of_lt
    ((single_le_sum (fun k _ => hcn k) (mem_univ j)).trans
      (le_add_of_nonneg_left (sum_nonneg fun i _ => hfn i))) hd
  unfold cost at ht'
  rw [← exp_add, exp_lt_one_iff] at ht'
  exact le_trans (Nat.cast_le.mpr (card_le_card hmark)) (by linarith)

#print axioms select_table
end FDBlock
