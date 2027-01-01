import E84FibExample

/-! Three records. A comparison between two occurrences can be more useful
than any one complete segment boundary at the same state capacity. -/
open Finset Equiv
namespace E84
namespace Three

def first (σ : Ranking 3) : Fin 2 := if σ 0 < σ 2 then 0 else 1
def bit (σ : Ranking 3) (t : Fin 4) : Fin 2 := if (σ 1).val < t.val then 1 else 0
def recover (s : Fin 2) (t : Fin 4) (b : Fin 2) (i : Fin 3) : Bool :=
  if i=1 then decide (b=1) else
  if (s=0 ↔ i=0) then decide (b.val<t.val) else decide (b.val+1<t.val)

theorem works : Feasible 3 1 1 := by
  apply (protocol_iff ..).mpr
  refine ⟨first,bit,recover,?_⟩
  intro σ _ t
  have ha : (σ 0).val ≠ (σ 1).val := fun h => (by decide : (0:Fin 3)≠1) (σ.injective (Fin.ext h))
  have hb : (σ 0).val ≠ (σ 2).val := fun h => (by decide : (0:Fin 3)≠2) (σ.injective (Fin.ext h))
  have hc : (σ 1).val ≠ (σ 2).val := fun h => (by decide : (1:Fin 3)≠2) (σ.injective (Fin.ext h))
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    change recover (first σ) (t : Fin 4) (bit σ t) _ = decide _ <;>
    unfold recover first bit <;>
    split_ifs <;> simp_all only [decide_eq_decide, not_true_eq_false, true_iff, iff_true,
      not_false_eq_true, false_iff, iff_false, show (1:Fin 2)≠0 by decide,
      show (2:Fin 3)≠0 by decide, show (1:Fin 3)≠0 by decide] <;> omega

lemma every_cut {t : ℕ} (h1 : 0<t) (h2 : t<3) :
    3 ≤ (univ.image (answer (n:=3) t)).card := by
  let last : Fin 3 := if t=1 then 0 else 2
  let p : Fin 3 → Ranking 3 := fun i => swap i last
  have hi : Function.Injective (answer t ∘ p) := by
    intro i j he
    by_contra hn
    have hv := congrFun he i
    by_cases hj : i=last
    · subst i
      simp only [p,Function.comp_apply,answer,swap_apply_left,swap_apply_right,decide_eq_decide] at hv
      unfold last at *
      split_ifs at * <;> omega
    · simp only [p,Function.comp_apply,answer,swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hn hj,decide_eq_decide] at hv
      unfold last at *
      split_ifs at * <;> omega
  have h := card_le_card (show univ.image (answer t ∘ p) ⊆ univ.image (answer t) from
    fun y hy => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem _ (mem_univ _))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at h
  exact h

theorem no_cut {t : ℕ} (h1 : 0<t) (h2 : t<3) (z : Ranking 3 → Fin 2)
    (d : Fin 2 → Fin 3 → Bool) : ¬∀ σ, d (z σ)=answer t σ := by
  intro h
  have hle : univ.image (answer t) ⊆ univ.image d := by
    intro y hy
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨z σ,mem_univ _,h σ⟩
  have e := (every_cut h1 h2).trans ((card_le_card hle).trans card_image_le)
  simp at e

theorem optimal : E84.optimal 3 1 = 1 := by
  have hu := optimal_le works
  by_contra! he
  have h := optimal_works 3 1
  rw [show E84.optimal 3 1=0 by omega,protocol_iff] at h
  obtain ⟨z,e,d,hh⟩ := h
  exact no_cut (t:=1) (by decide) (by decide) z (fun b => d b 1 0)
    (fun σ => by
      have h' := hh σ (mem_univ _) 1
      rw [show e σ 1=0 by have := (e σ 1).isLt;omega] at h'
      exact h')
end Three
end E84
