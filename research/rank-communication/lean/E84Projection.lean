import E84Base

/-! Exact messages for a known second predicate on a fixed-size unknown prefix. -/
open Finset
namespace E84
variable {α : Type} [DecidableEq α]

/-- A lossless single fixed width message, with arbitrary shared codebook. -/
def EncodableAt (A : Finset α) (b : ℕ) : Prop :=
  ∃ e : (↥A) → Fin (2^b), ∃ d : Fin (2^b) → Option α,
    ∀ a : ↥A, d (e a) = some a.val

omit [DecidableEq α] in
theorem encodable_iff (A : Finset α) (b : ℕ) :
    EncodableAt A b ↔ bits A.card ≤ b := by
  rw [fits]
  constructor
  · rintro ⟨e,d,h⟩
    have hi : Function.Injective e := by
      intro a c he
      apply Subtype.ext
      apply Option.some.inj
      rw [← h, ← h, he]
    simpa using Fintype.card_le_of_injective e hi
  · intro h
    classical
    have hh : Fintype.card (↥A) ≤ 2^b := by simpa
    let e := (Fintype.equivFin (↥A)).toEmbedding.trans (Fin.castLEEmb hh)
    let d : Fin (2^b) → Option α := fun i =>
      if h' : ∃ x, e x = i then some (Classical.choose h').val else none
    refine ⟨e,d,fun a => ?_⟩
    have ha : ∃ x, e x = e a := ⟨a,rfl⟩
    simp only [d, dif_pos ha]
    rw [e.injective (Classical.choose_spec ha)]

omit [DecidableEq α] in
theorem prefix_bits (U : Finset α) (k b : ℕ) :
    EncodableAt (U.powersetCard k) b ↔ bits (U.card.choose k) ≤ b := by
  rw [encodable_iff,card_powersetCard]

def visible (U V : Finset α) (k : ℕ) : Finset (Finset α) :=
  (U.powersetCard k).image (fun X => X ∩ V)

def window (m k v : ℕ) := Icc (k-(m-v)) (min k v)

lemma mem_visible {U V X : Finset α} {k : ℕ} (h : V ⊆ U) :
    X ∈ visible U V k ↔ X ⊆ V ∧ X.card ∈ window U.card k V.card := by
  have hu : (U \ V).card = U.card - V.card := by
    have hv := card_sdiff_add_card_inter U V
    rw [inter_eq_right.mpr h] at hv
    omega
  simp only [visible, mem_image, mem_powersetCard, window, mem_Icc, le_min_iff]
  constructor
  · rintro ⟨a, ⟨ha, hk⟩, rfl⟩
    have hb : a \ V ⊆ U \ V := by
      intro x hx
      rw [mem_sdiff] at *
      exact ⟨ha hx.1,hx.2⟩
    have hc := card_le_card hb
    have hd := card_sdiff_add_card_inter a V
    exact ⟨inter_subset_right,by omega,by omega,card_le_card inter_subset_right⟩
  · rintro ⟨hX,ha,hb,hc⟩
    obtain ⟨w,hw,hk⟩ := exists_subset_card_eq
      (show k-X.card ≤ (U \ V).card by omega)
    have hv : Disjoint w V := by
      exact disjoint_left.mpr fun a hw' => (mem_sdiff.mp (hw hw')).2
    have hx : Disjoint X w := hv.symm.mono_left hX
    refine ⟨X ∪ w,⟨union_subset (hX.trans h) (hw.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hx]
      omega
    · rw [union_inter_distrib_right, inter_eq_left.mpr hX, disjoint_iff_inter_eq_empty.mp hv,
          union_empty]

theorem visible_card {U V : Finset α} {k : ℕ} (h : V ⊆ U) :
    (visible U V k).card = ∑ j ∈ window U.card k V.card, V.card.choose j := by
  have eq : visible U V k = (window U.card k V.card).biUnion (fun j => V.powersetCard j) := by
    ext t
    simp only [mem_visible h, mem_biUnion, mem_powersetCard]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨_,hb,ha,rfl⟩
    · rintro ⟨j,hj,ha,rfl⟩
      exact ⟨ha,hj⟩
  have dis : Set.PairwiseDisjoint (↑(window U.card k V.card) : Set ℕ)
      (fun j => V.powersetCard j) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  rw [eq, card_biUnion dis]
  simp only [card_powersetCard]

theorem visible_iff {U V : Finset α} {k b : ℕ} (h : V ⊆ U) :
    EncodableAt (visible U V k) b ↔
      bits (∑ j ∈ window U.card k V.card, V.card.choose j) ≤ b := by
  rw [encodable_iff,visible_card h]

theorem visible_counts {U V : Finset α} {k : ℕ} (h : V ⊆ U) :
    (visible U V k).image card = window U.card k V.card := by
  ext j
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_visible h |>.mp hx).2
  · intro hj
    obtain ⟨x,hx,rfl⟩ := exists_subset_card_eq
      (show j ≤ V.card from (le_min_iff.mp (mem_Icc.mp hj).2).2)
    exact ⟨x,(mem_visible h).mpr ⟨hx,hj⟩,rfl⟩

theorem visible_count_bits {U V : Finset α} {k b : ℕ} (h : V ⊆ U) :
    EncodableAt ((visible U V k).image card) b ↔
    bits (min k V.card + 1 - (k-(U.card-V.card))) ≤ b := by
  rw [encodable_iff,visible_counts h,window,Nat.card_Icc]

theorem known_count {U V : Finset α} {k i : ℕ} (h : V ⊆ U)
    (hi : i ∈ window U.card k V.card) :
    (visible U V k).filter (fun a => a.card=i) = V.powersetCard i := by
  ext a
  simp only [mem_filter,mem_visible h,mem_powersetCard]
  constructor
  · exact fun h₀ => ⟨h₀.1.1,h₀.2⟩
  · rintro ⟨h₁,rfl⟩
    exact ⟨⟨h₁,hi⟩,rfl⟩

theorem bitmap_exact {U V : Finset α} {k : ℕ} (h : V ⊆ U)
    (hk : k ≤ U.card) (hv : V.card ≤ min k (U.card - k)) :
    bits (visible U V k).card = V.card := by
  have h1 := card_le_card h
  have h2 := le_min_iff.mp hv
  have eq : visible U V k = V.powerset := by
    ext a
    simp only [mem_visible h,mem_powerset,window,mem_Icc]
    exact and_iff_left_of_imp fun ha => by have := card_le_card ha; omega
  rw [eq,card_powerset,bits_pow]
end E84
