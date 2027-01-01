import E84Three
import E84ColorOpt

/-! Compose arbitrary zero-error codes on consecutive intervals.
The stored budget pays for the split and both local states. Only the
active interval spends the query message. No advice about t is used. -/
open Finset
noncomputable section
namespace E84.Glue
variable {a b n m S L R B : ℕ}

/-- Local ranks in a publicly enumerated set of occurrences. -/
lemma reindex (σ : Ranking n) (X : Finset (Fin n)) (h : X.card=m) (start : ℕ)
    (ok : ∀ i∈X, start ≤ (σ i).val ∧ (σ i).val < start+m) :
    ∃ p : Ranking m, ∀ i (hi : i∈X),
      (σ i).val = start + (p (equivFinOfCardEq h ⟨i,hi⟩)).val := by
  let e := equivFinOfCardEq h
  let f : Fin m → Fin m := fun j =>
    ⟨(σ (e.symm j).val).val - start,by
      have := ok _ (e.symm j).property
      omega⟩
  have inj : Function.Injective f := by
    intro u v he
    have he' : (σ (e.symm u).val).val - start = (σ (e.symm v).val).val - start :=
      congrArg Fin.val he
    apply e.symm.injective
    apply Subtype.ext
    apply σ.injective
    apply Fin.ext
    have := ok _ (e.symm u).property
    have := ok _ (e.symm v).property
    omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i hi
  change (σ i).val = start + ((σ (e.symm (e ⟨i,hi⟩)).val).val - start)
  rw [e.symm_apply_apply]
  exact (Nat.add_sub_of_le (ok i hi).1).symm

abbrev Top (a b : ℕ) := ↥((univ : Finset (Fin (a+b))).powersetCard a)
def head (σ : Ranking (a+b)) : Top a b :=
  ⟨node a σ,mem_powersetCard.mpr ⟨subset_univ _,node_card σ (by omega)⟩⟩
lemma hcard (x : Top a b) : x.val.card=a := (mem_powersetCard.mp x.property).2
lemma tcard (x : Top a b) : x.valᶜ.card=b := by simp [card_compl,hcard x]
lemma count (a b : ℕ) : Fintype.card (Top a b) = (a+b).choose a := by
  simp [Top,card_powersetCard]

theorem join (hL : Feasible a L B) (hR : Feasible b R B)
    (cap : (a+b).choose a * (2^L * 2^R) ≤ 2^S) : Feasible (a+b) S B := by
  classical
  obtain ⟨z₁,e₁,d₁,ok₁⟩ := (protocol_iff ..).mp hL
  obtain ⟨z₂,e₂,d₂,ok₂⟩ := (protocol_iff ..).mp hR
  have left (σ : Ranking (a+b)) := reindex σ (head σ).val (hcard (head σ)) 0
    (fun i hi => ⟨Nat.zero_le _,by simpa using (node_mem σ i).mp (show i∈node a σ from hi)⟩)
  have right (σ : Ranking (a+b)) := reindex σ (head σ).valᶜ (tcard (head σ)) a
    (fun i hi => ⟨not_lt.mp (fun h => mem_compl.mp hi ((node_mem σ i).mpr h)),(σ i).isLt⟩)
  choose p hp using left
  choose q hq using right
  let V := Top a b × Fin (2^L) × Fin (2^R)
  haveI : Nonempty V := ⟨head (1 : Ranking (a+b)),⟨0,by positivity⟩,⟨0,by positivity⟩⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin (2^S)) by
      simpa only [V,Fintype.card_prod,count,Fintype.card_fin] using cap)
  let k₁ := fun t : Fin (a+b+1) => (⟨min t.val a,by omega⟩ : Fin (a+1))
  let k₂ := fun t : Fin (a+b+1) => (⟨t.val-a,by omega⟩ : Fin (b+1))
  let get := fun (v : V) (t : Fin (a+b+1)) (y : Fin (2^B)) (i : Fin (a+b)) =>
    if hi : i∈v.1.val then
      if t.val≤a then d₁ v.2.1 (k₁ t) y (equivFinOfCardEq (hcard v.1) ⟨i,hi⟩) else true
    else
      if t.val≤a then false else
      d₂ v.2.2 (k₂ t) y (equivFinOfCardEq (tcard v.1) ⟨i,mem_compl.mpr hi⟩)
  apply (protocol_iff ..).mpr
  refine ⟨fun σ => enc (head σ,z₁ (p σ),z₂ (q σ)),
    fun σ t => if t.val≤a then e₁ (p σ) (k₁ t) else e₂ (q σ) (k₂ t),
    fun v => get (Function.invFun enc v),?_⟩
  intro σ _ t
  dsimp only
  rw [Function.leftInverse_invFun enc.injective _]
  funext i
  simp only [get]
  by_cases hi : i∈(head σ).val
  · rw [dif_pos hi]
    have h := hp σ i hi
    by_cases ht : t.val≤a
    · rw [if_pos ht,if_pos ht,ok₁ _ (mem_univ _)]
      simp only [ask,answer,k₁,decide_eq_decide]
      omega
    · rw [if_neg ht]
      have h' := (node_mem (t:=a) σ i).mp hi
      simp only [ask,answer,eq_comm (a:=true),decide_eq_true_eq]
      omega
  · rw [dif_neg hi]
    have h := hq σ i (mem_compl.mpr hi)
    by_cases ht : t.val≤a
    · rw [if_pos ht]
      simp only [ask,answer,eq_comm (a:=false),decide_eq_false_iff_not]
      omega
    · rw [if_neg ht,if_neg ht,ok₂ _ (mem_univ _)]
      simp only [ask,answer,k₂,decide_eq_decide]
      omega

/-- Even an unrestricted state needs the whole order if future messages are empty. -/
theorem silent (n S : ℕ) : Feasible n S 0 ↔ n.factorial ≤ 2^S := by
  rw [protocol_iff]
  constructor
  · rintro ⟨z,e,d,hd⟩
    have inj : Function.Injective z := by
      intro σ τ he
      apply Equiv.ext
      intro i
      have obs (t : Fin (n+1)) : (σ i).val<t.val ↔ (τ i).val<t.val := by
        have h := congrFun ((hd σ (mem_univ _) t).symm.trans
          (show d (z σ) t (e σ t) = ask n t τ by
            rw [he,show e σ t=e τ t by
                  have := (e σ t).isLt
                  have := (e τ t).isLt
                  norm_num at *
                  omega]
            exact hd τ (mem_univ _) _)) i
        simpa only [ask,answer,decide_eq_decide] using h
      have h := obs ⟨(σ i).val,by omega⟩
      have h' := obs ⟨(τ i).val,by omega⟩
      apply Fin.ext
      simp only at h h'
      omega
    simpa only [Ranking,Fintype.card_perm,Fintype.card_fin] using Fintype.card_le_of_injective z inj
  · intro h
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Ranking n) ≤ Fintype.card (Fin (2^S)) by
        simpa only [Ranking,Fintype.card_perm,Fintype.card_fin] using h)
    exact ⟨enc,fun _ _ => 0,fun s t _ => ask n t (Function.invFun enc s),
      fun σ _ _ => by dsimp only; rw [Function.leftInverse_invFun enc.injective _]⟩

lemma two : Feasible 2 0 1 := by
  refine ⟨fun _ => 0,fun s t _ =>
    card_image_le.trans (card_le_univ _ |>.trans ?_)⟩
  simp only [Ranking,Fintype.card_perm,Fintype.card_fin]
  decide

/-- Five bits total. Store the set of the top three and one comparison in
that set. Any request costs at most one more bit, versus two for the best
common label written one bit at each occurrence. -/
theorem five : optimal 5 5 = 1 ∧ Color.minimum 5 2 = 2 := by
  have hu := optimal_le (join (S:=5) Three.works two (by decide))
  change optimal 5 5 ≤ 1 at hu
  constructor
  · have h : optimal 5 5 ≠ 0 := by
      intro h
      have bad := optimal_works 5 5
      rw [h,silent] at bad
      exact absurd bad (by decide)
    omega
  · change bits 3 = 2
    have h : bits 3 ≤ 2 := fits.mpr (by decide)
    have h' : ¬bits 3 ≤ 1 := fun he => absurd (fits.mp he) (by decide)
    omega

end E84.Glue
