import E84Color
open Finset
noncomputable section
namespace E84.Color
variable {n m t : ℕ} {f z : Fin n → Fin m}

def reached (f : Fin n → Fin m) (t : ℕ) (j : Fin m) :=
  univ.filter fun i => f i=j ∧ i.val<t

lemma hits_eq (f : Fin n → Fin m) (t : ℕ) (j : Fin m) :
    hits f t j = (reached f t j).card := by
  simp [hits,mult,tag,reached]

lemma hits_all {j : Fin m} (h : ∀ i : Fin n,f i=j → i.val<t) : hits f t j=mult f j := by
  rw [hits_eq,mult]
  congr 1
  ext i
  simp only [reached,mem_filter,mem_univ,true_and]
  exact and_iff_left_of_imp (h i)

lemma hits_none {j : Fin m} (h : ∀ i : Fin n, f i=j → t ≤ i.val) : hits f t j=0 := by
  rw [hits_eq,card_eq_zero]
  ext i
  constructor
  · intro hi
    obtain ⟨_,he,ht⟩ := mem_filter.mp hi
    exact False.elim ((not_lt.mpr (h i he)) ht)
  · simp

lemma hits_step (f : Fin n → Fin m) (j : Fin m) (ht : t<n) :
    hits f (t+1) j ≤ hits f t j+1 := by
  rw [hits_eq,hits_eq]
  apply le_trans _ (card_insert_le ⟨t,ht⟩ (reached f t j))
  apply card_le_card
  intro i hi
  obtain ⟨_,he,ha⟩ := mem_filter.mp hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h|h
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,he,h⟩)
  · exact mem_insert.mpr (Or.inl (Fin.ext h))

theorem visits (f : Fin n → Fin m) (j : Fin m) (k : ℕ) (hk : k≤mult f j) :
    ∃ t≤n,hits f t j=k := by
  have hz : ∃ t,k≤hits f t j :=
    ⟨n,by rw [hits_all (fun i _ => i.isLt)];exact hk⟩
  have ht : Nat.find hz ≤ n :=
    Nat.find_min' hz (by rw [hits_all (fun i _ => i.isLt)];exact hk)
  refine ⟨_,ht,le_antisymm ?_ (Nat.find_spec hz)⟩
  by_cases h : Nat.find hz=0
  · rw [h,hits_none (fun _ _ => Nat.zero_le _)]
    omega
  have he := Nat.find_min hz (show Nat.find hz-1<Nat.find hz by omega)
  have ha := hits_step f j (show Nat.find hz-1<n by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤Nat.find hz)] at ha
  omega

lemma factor_le (f : Fin n → Fin m) (t : ℕ) (j : Fin m) :
    split f t j ≤ ∏ i,split f t i := by
  rw [← mul_prod_erase univ _ (mem_univ j)]
  exact Nat.le_mul_of_pos_right _ (prod_pos fun i _ => split_pos ..)

lemma only_one (hf : Monotone f) (ht : t<n) :
    ∏ j,split f t j = split f t (f ⟨t,ht⟩) := by
  apply prod_eq_single_of_mem _ (mem_univ _)
  intro i _ h
  unfold split
  rcases lt_or_gt_of_ne h with hl|hr
  · rw [hits_all (fun a ha => ?_),Nat.choose_self]
    by_contra! hb
    exact (not_lt.mpr (hf (show (⟨t,ht⟩ : Fin n) ≤ a from hb))) (ha.symm ▸ hl)
  · rw [hits_none (fun a ha => ?_),Nat.choose_zero_right]
    by_contra! hb
    exact (not_lt.mpr (hf (show a ≤ (⟨t,ht⟩ : Fin n) from hb.le))) (ha.symm ▸ hr)

end E84.Color
