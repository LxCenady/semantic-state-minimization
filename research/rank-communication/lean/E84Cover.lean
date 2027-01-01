import E84Risk
open Finset Real
noncomputable section
namespace E84
/-! Finite simultaneous covering and an independent binary likelihood bound.
No probability space or asymptotic coding theorem is assumed. -/

lemma miss_bound {W a b : ℝ} {M : ℕ} (hW : 0<W) (hb : 0<b) (hab : a≤b)
    (h : log W < M*(a/b)) : W*(b-a)^M < b^M := by
  have h1 : W*exp (M*(-(a/b))) < 1 := by
    rw [← exp_log hW,← exp_add]
    exact exp_lt_one_iff.mpr (by linarith)
  have hr : W*((b-a)/b)^M < 1 := by
    rw [exp_nat_mul] at h1
    have hu : (b-a)/b ≤ exp (-(a/b)) := by
      rw [sub_div,div_self hb.ne']
      linarith only [add_one_le_exp (-(a/b))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hab) hb.le) hu _) hW.le) h1
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos hb M)] at hr
  exact hr

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

lemma missed (M : ℕ) (s : Finset β) :
    let bad := (univ : Finset (Fin M → β)).filter (fun f => ∀ i, f i ∉ s)
    bad.card ≤ (Fintype.card β - s.card)^M := by
  let bad := (univ : Finset (Fin M → β)).filter (fun f => ∀ i, f i ∉ s)
  let g : bad → Fin M → ↥(sᶜ) := fun f i =>
    ⟨f.val i,mem_compl.mpr ((mem_filter.mp f.property).2 i)⟩
  have hi : Function.Injective g :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  have h := Fintype.card_le_of_injective g hi
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,card_compl] using h

theorem cover [Nonempty α] [Nonempty β] (M : ℕ) (accept : α → Finset β)
    (h : ∀ a, log (Fintype.card α) < (M:ℝ)*((accept a).card/Fintype.card β : ℝ)) :
    ∃ table : Fin M → β, ∀ a, ∃ i, table i ∈ accept a := by
  classical
  let W := Fintype.card α
  let N := Fintype.card β
  let bad (a : α) := (univ : Finset (Fin M → β)).filter (fun f => ∀ i, f i ∉ accept a)
  have hw : 0<W := Fintype.card_pos
  have hn : 0<N := Fintype.card_pos
  have hf : ∀ a : α, W*(bad a).card < N^M := by
    intro a
    have he := card_le_univ (accept a)
    have ht := miss_bound (W:=W) (a:=(accept a).card) (b:=N)
      (by exact_mod_cast hw) (by exact_mod_cast hn)
      (by exact_mod_cast he) (h a)
    have he' : W*(N-(accept a).card)^M < N^M := by
      rw [← Nat.cast_sub (show (accept a).card ≤ N from he)] at ht
      exact_mod_cast ht
    exact lt_of_le_of_lt (Nat.mul_le_mul_left W (missed M (accept a))) he'
  have hb : (univ.biUnion bad).card < (univ : Finset (Fin M → β)).card := by
    refine lt_of_le_of_lt card_biUnion_le ?_
    have hs := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun a _ => hf a)
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at hs
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_left hs
  by_contra! hh
  apply not_le_of_gt hb
  refine card_le_card fun f _ => ?_
  obtain ⟨a,ha⟩ := hh f
  exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha⟩⟩

/-- A counting bound valid even for deterministic coordinates (probability 1). -/
theorem likelihood [DecidableEq α] (s : Finset (α → Bool)) (p : α → Bool → ℝ)
    (hn : ∀ i b, 0 ≤ p i b) (h1 : ∀ i, p i true + p i false = 1)
    {L : ℝ} (h : ∀ x ∈ s, (∀ i, 0 < p i (x i)) ∧ (∑ i,-log (p i (x i))) ≤ L) :
    (s.card:ℝ) ≤ exp L := by
  have ht : ∑ x : α → Bool, ∏ i,p i (x i) = 1 := by
    rw [← Fintype.prod_sum p]
    simp only [Fintype.sum_bool,h1,prod_const_one]
  have he : ∑ _x ∈ s, exp (-L) ≤ ∑ x ∈ s,∏ i,p i (x i) := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hp,hc⟩ := h x hx
    rw [← log_le_log_iff (exp_pos _) (prod_pos (fun i _ => hp i)),
      log_exp,log_prod univ _ (fun i _ => (hp i).ne')]
    rw [sum_neg_distrib] at hc
    linarith
  have hs := he.trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun x _ _ => prod_nonneg (fun i _ => hn i _)))
  rw [ht,sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at hs
  exact hs
end E84
