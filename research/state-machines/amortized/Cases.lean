import Cut
import Seeds
noncomputable section
open Finset FDBlock
namespace FDStar
variable {V S : Type} [Fintype V] [DecidableEq V] [DecidableEq S]
    {s p : Equiv.Perm V} {z : V → S} {T : Finset S}

def lump (T : Finset S) (i : S) : Bin T.card :=
  if h : i ∈ T then some (T.equivFin ⟨i,h⟩) else none

lemma compress {L A M : ℕ} (ht : T ⊆ live z) (hs : follows z s) (hp : follows z p)
    (D : Finset V) (hd : Starts s D)
    (hj : D.card + (select z T \ (select z T).image s).card ≤ L)
    (hh : A ≤ ((select z T).filter (fun x => z (p x) ∈ T ∧
      (cell z (z (p x))).card ≤ M)).card) : possible s p T.card L A M := by
  let c := lump T ∘ z
  let R := select z T
  have live' (x) : c x ≠ none ↔ z x ∈ T := by unfold c; simp only [Function.comp_apply,lump];split <;> simp_all only [ne_eq,not_false_eq_true,not_true_eq_false,reduceCtorEq]
  have h1 (i : Fin T.card) : ∃ x, c x = some i := by
    let a := T.equivFin.symm i
    obtain ⟨x,_,he⟩ := mem_image.mp (ht a.property)
    exact ⟨x,by simp [c,lump,he,a.property,a]⟩
  have rows (w : Equiv.Perm V) (h : follows z w) :
      ∃ r e, edgeRow c w r e := by
    obtain ⟨r,e,he⟩ := h
    refine ⟨fun i b => lump T (r (T.equivFin.symm i).val b),e,?_⟩
    intro x i hxi
    have hx := (live' x).mp (by rw [hxi];simp)
    have hi : T.equivFin ⟨z x,hx⟩ = i := by simpa [c,lump,hx] using hxi
    simp [c,he,← hi]
  obtain ⟨u,d,hu⟩ := rows s hs
  obtain ⟨v,e,hv⟩ := rows p hp
  obtain ⟨H,hH,hA⟩ := exists_subset_card_eq hh
  refine ⟨c,u,v,d,e,D ∪ (R \ R.image s),H,h1,hu,hv,?_,?_,(card_union_le _ _).trans hj,hA,?_⟩
  · intro x
    obtain ⟨y,hy,a⟩ := hd x
    exact ⟨_,mem_union_left _ hy,a⟩
  · intro x hx h
    apply mem_union_right
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(live' _).mp h⟩,?_⟩
    intro he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    obtain rfl := s.injective he
    exact (live' _).mpr (mem_filter.mp hy).2 hx
  · intro x hx
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp (hH hx)
    refine ⟨(live' _).mpr (mem_filter.mp ha).2,(live' _).mpr hb,
      le_trans (card_le_card ?_) hc⟩
    intro y hy
    have eq := mem_cell.mp hy
    have hy' := (live' y).mp (eq.symm ▸ (live' _).mpr hb)
    have he : T.equivFin ⟨z y,hy'⟩ = T.equivFin ⟨z (p x),hb⟩ := by
      simpa [c,lump,hb,hy'] using eq
    exact mem_cell.mpr (congrArg Subtype.val (T.equivFin.injective he))

lemma small_cut {M : ℕ} (m E : ℕ) (D : Finset V) (hd : Starts s D) (hD : D.card ≤ E)
    (hs : follows z s) (hp : follows z p)
    (hc : (select z (heavy z m)).card ≤ 46*E) (hm : m ≤ M) :
    possible s p (live z).card E (Fintype.card V - 46*E) M := by
  have he : select z (live z) = univ := by
    ext x; exact iff_of_true (mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩) (mem_univ _)
  apply compress (T := live z) (fun _ h => h) hs hp D hd
  · rw [he,show univ.image s = univ from eq_univ_of_forall
      (fun y => mem_image.mpr ⟨_,mem_univ _,s.apply_symm_apply y⟩)]
    simpa using hD
  · rw [he]
    let B := select z (heavy z m)
    have H := card_sdiff_add_card_eq_card (subset_univ (B.image p.symm))
    rw [card_univ,card_image_of_injective _ p.symm.injective] at H
    apply le_trans (b := (univ \ B.image p.symm).card) (by unfold B at *; omega)
    apply card_le_card
    intro x hx
    have h : z (p x) ∈ live z := mem_image_of_mem _ (mem_univ _)
    refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
    apply le_of_not_gt
    intro hn
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨p x,mem_filter.mpr
      ⟨mem_univ _,mem_filter.mpr ⟨h,hm.trans hn.le⟩⟩,p.symm_apply_apply x⟩)

lemma big_cut (m E M : ℕ) (D : Finset V) (hd : Starts s D) (hD : D.card ≤ E)
    (hs : follows z s) (hp : follows z p) (bound : ∀ a, (cell z a).card ≤ M)
    (hc : 46*E < (select z (heavy z m)).card) (ht : m * (heavy z m).card ≤ 2*E) :
    possible s p (heavy z m).card (5*E) (42*E) M := by
  apply compress (T := heavy z m) (filter_subset _ _) hs hp D hd
  · rw [enters]
    have := exits z m hs
    omega
  · let T := heavy z m
    let R := select z T
    let B := (R.image p \ R).image p.symm
    have he : B.card ≤ 4*E := by
      unfold B R T
      rw [card_image_of_injective _ p.symm.injective]
      have := exits z m hp
      omega
    have ha := card_sdiff_add_card R B
    have h := card_le_card (show R ⊆ R ∪ B from subset_union_left)
    have hb : 46*E < R.card := hc
    apply le_trans (b := (R \ B).card) (by omega)
    apply card_le_card
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨h1,?_,bound _⟩
    have h3 : p x ∈ R := by
      by_contra hn
      exact h2 (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ h1,hn⟩,p.symm_apply_apply _⟩)
    exact (mem_filter.mp h3).2
end FDStar
