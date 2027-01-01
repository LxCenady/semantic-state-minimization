import E84Types
open Equiv Finset
noncomputable section
namespace E84

variable {α β : Type*}

def fuse {p q : α → β} (e : ∀ b, {i // p i=b} ≃ {i // q i=b}) :=
  (sigmaFiberEquiv p).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv q))

lemma fuse_eval {p q : α → β} (e : ∀ b, {i // p i=b} ≃ {i // q i=b})
    {b} (i : {i // p i=b}) : fuse e i.val = (e b i).val := by
  change fuse e (sigmaFiberEquiv p ⟨b,i⟩) = _
  rw [fuse,trans_apply,symm_apply_apply]
  rfl

lemma fuse_push {p q : α → β} (e : ∀ b, {i // p i=b} ≃ {i // q i=b}) : q ∘ fuse e=p := by
  funext i
  simpa only [Function.comp_apply,fuse_eval e (b:=p i) ⟨i,rfl⟩] using
    (e (p i) ⟨i,rfl⟩).property

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype β] in
lemma orbit_iff {p f : α → β} : f ∈ orbit p ↔ ∀ j, mult f j=mult p j := by
  refine ⟨fun h => mult_orbit h, fun h => ?_⟩
  let e := fun b => Fintype.equivOfCardEq (show
    Fintype.card {i // f i=b} = Fintype.card {i // p i=b} by
      simpa only [Fintype.card_subtype,mult] using h b)
  exact mem_image.mpr ⟨fuse e,mem_univ _,fuse_push e⟩

theorem fiber_exact (p : α → β) {g : α → β} (h : g ∈ orbit p) :
    (univ.filter fun σ : Perm α => p ∘ σ=g).card = ∏ b,(mult p b).factorial := by
  refine le_antisymm (fiber_bound p h) ?_
  obtain ⟨τ,_,rfl⟩ := mem_image.mp h
  let W := fun b => {i // p i=b}
  let D := fun e : ∀ b, Perm (W b) => τ.trans (fuse e)
  have hi : Function.Injective D := by
    intro u v he
    funext b
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have hh := DFunLike.congr_fun he (τ.symm i.val)
    simpa only [D,trans_apply,apply_symm_apply,fuse_eval u i,fuse_eval v i] using hh
  have hu : univ.image D ⊆ univ.filter (fun σ : Perm α => p ∘ σ=p ∘ τ) := by
    intro σ hσ
    obtain ⟨e,_,rfl⟩ := mem_image.mp hσ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact congrArg (fun f => f ∘ τ) (fuse_push e)
  have ht := card_le_card hu
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_pi] at ht
  simpa only [W,Fintype.card_perm,Fintype.card_subtype,mult] using ht

theorem orbit_exact (p : α → β) :
    (orbit p).card * (∏ b,(mult p b).factorial) = (Fintype.card α).factorial := by
  have h := card_eq_sum_card_image (fun σ : Perm α => p ∘ σ) univ
  rw [card_univ,Fintype.card_perm] at h
  rw [h]
  refine Eq.trans ?_ (sum_congr rfl (fun g hg => (fiber_exact p hg).symm))
  rw [sum_const,smul_eq_mul]
  rfl

end E84
