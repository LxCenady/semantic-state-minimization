import Tile
noncomputable section
open Finset
namespace FDStar
variable {V : Type} [DecidableEq V] [Fintype V]

lemma take_tile (s p : Equiv.Perm V) (col : V → Split.L) (R : Finset V)
    (h : 1152 < (pool s p R).card) :
    ∃ T ⊆ R, ∃ P, Good s p col T P ∧ 2*P.card+1 ≤ T.card ∧ T.card ≤ 7 := by
  have ht : Fintype.card (Split.L × Bool × Bool × Bool) = 64 := by
    simp [Split.L, Split.B]
  obtain ⟨t,hh⟩ := bucket (signature s p col) (pool s p R) (by rw [ht]; exact h)
  obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := triple s p _ hh
  simp only [mem_filter,pool] at hx hy hz
  exact tile hx.1.2 hy.1.2 hz.1.2 a b c (hx.2.trans hy.2.symm)

/-- Each tile consumes at most seven vertices, precluding at most
twenty-one future centres. The cost inequality keeps the integer slack. -/
lemma pack (s p : Equiv.Perm V) (col : V → Split.L) (R : Finset V) :
    ∃ P, Good s p col R P ∧ 42*P.card + (pool s p R).card ≤ 21*R.card + 1173 := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : 1152 < (pool s p R).card
    · obtain ⟨T,ht,P,hp,h1,h2⟩ := take_tile s p col R h
      have he := card_sdiff_add_card_eq_card ht
      obtain ⟨Q,hq,h3⟩ := ih (R \ T) (ssubset_iff_of_subset sdiff_subset |>.mpr (by
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
        exact ⟨x,ht hx,by simp [hx]⟩))
      have hg := separate hq hp disjoint_sdiff_self_left
      rw [sdiff_union_of_subset ht] at hg
      exact ⟨_,hg,by have := lost s p R T; have := card_union_le Q P; omega⟩
    · obtain ⟨P,hp,hc⟩ := pairs s p col R
      exact ⟨P,hp,by omega⟩

theorem partition_bound (s p : Equiv.Perm V) (col : V → Split.L) :
    ∃ P, Good s p col univ P ∧ 42*P.card ≤ 20*Fintype.card V + 1173 := by
  obtain ⟨P,hp,h⟩ := pack s p col univ
  have he : pool s p univ = univ := by ext; simp [pool]
  rw [he,card_univ] at h
  exact ⟨P,hp,by omega⟩

#print axioms partition_bound
end FDStar
