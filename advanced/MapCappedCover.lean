import FaceAntichain
import MapCore

/-! A coordinate selector on the k-subsets of n letters. A single cycle
on k+1 letters suffices. Every other row tests a letter outside that cycle. -/
namespace SSM.MapCapped
noncomputable section
open scoped Classical
open Finset SSM.Semantic
variable {n k : ℕ}

abbrev layer (n k : ℕ) := (univ : Face n).powersetCard k

theorem layer_card (n k : ℕ) : Fintype.card (layer n k) = n.choose k := by
  simp [layer,card_powersetCard]

theorem in_layer (S : Face n) : S ∈ layer n k ↔ S.card = k := by
  simp [layer,mem_powersetCard]

def next (i : Fin (k+1)) : Fin (k+1) :=
  Fin.lastCases (motive:=fun _ => Fin (k+1)) 0 (fun j => j.succ) i

theorem next_ne (pos : 0 < k) (i : Fin (k+1)) : next i ≠ i := by
  induction i using Fin.lastCases with
  | last => rw [next,Fin.lastCases_last]; intro h; have g : 0 = k := congrArg Fin.val h; omega
  | cast i => rw [next,Fin.lastCases_castSucc]; intro h; have g : i.val + 1 = i.val := congrArg Fin.val h; omega

theorem boundary (P : Fin (k+1) → Prop) (inside : ∃ i, P i) (outside : ∃ i, ¬P i) :
    ∃ i, ¬P i ∧ P (next i) := by
  by_contra bad
  have back (i) (h : P (next i)) : P i :=
    Classical.byContradiction fun no => bad ⟨i,no,h⟩
  have step (i : Fin k) : P i.succ → P i.castSucc := by
    simpa only [next,Fin.lastCases_castSucc] using back i.castSucc
  have zero (i : Fin (k+1)) : P i → P 0 := by
    induction i using Fin.induction with
    | zero => exact id
    | succ i ih => exact fun h => ih (step i h)
  obtain ⟨x,hx⟩ := inside
  obtain ⟨y,hy⟩ := outside
  have last : P (Fin.last k) := back _ (by rw [next,Fin.lastCases_last]; exact zero x hx)
  exact hy (Fin.reverseInduction (motive:=P) last step y)

def Hits (p : ↥(layer n k) → Fin n) :=
  (∀ S, p S ∈ S.val) ∧
  ∀ T : Face n, T.Nonempty → T.card ≤ k → ∃ S : ↥(layer n k), T ⊆ S.val ∧ p S ∈ T

theorem selector (pos : 0 < k) (lt : k < n) : ∃ p : ↥(layer n k) → Fin n, Hits p := by
  obtain ⟨U,_,_,size⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Face n)) (by simp : (∅ : Face n).card ≤ k+1)
    (by simpa using lt)
  let b := (Fintype.equivFinOfCardEq (show Fintype.card U = k+1 by simp [size])).symm
  let a (i) := (b i).val
  have mem (i) : a i ∈ U := (b i).property
  have inj : Function.Injective a := fun _ _ e => b.injective (Subtype.ext e)
  have erased (i) : (U.erase (a i)).card = k := by rw [card_erase_of_mem (mem i),size]; simp
  have choose (S : ↥(layer n k)) : ∃ j ∈ S.val,
      (¬S.val ⊆ U → j ∉ U) ∧ (∀ i, S.val = U.erase (a i) → j = a (next i)) := by
    by_cases sub : S.val ⊆ U
    · have small := (in_layer _).mp S.property
      obtain ⟨x,hx,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨sub,fun e => by rw [e,size] at small; omega⟩)
      obtain ⟨i,hi⟩ := b.surjective ⟨x,hx⟩
      have eq : a i = x := congrArg Subtype.val hi
      have e : S.val = U.erase (a i) := eq_of_subset_of_card_le
        (subset_erase.mpr ⟨sub,by rwa [eq]⟩) (by rw [erased,small])
      refine ⟨a (next i),e.symm ▸ mem_erase.mpr ⟨inj.ne (next_ne pos i),mem _⟩,
        fun no => (no sub).elim,?_⟩
      intro t ht
      rw [inj ((erase_inj U (mem i)).mp (e.symm.trans ht))]
    · obtain ⟨j,hj,out⟩ := not_subset.mp sub
      exact ⟨j,hj,fun _ => out,fun i e => (sub (e.symm ▸ erase_subset _ _)).elim⟩
  choose p hp using choose
  refine ⟨p,fun s => (hp s).1,?_⟩
  intro T ne le
  by_cases sub : T ⊆ U
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi⟩ := b.surjective ⟨x,sub hx⟩
    obtain ⟨y,hy,out⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun e => by rw [e,size] at le; omega⟩)
    obtain ⟨j,hj⟩ := b.surjective ⟨y,hy⟩
    obtain ⟨t,miss,hit⟩ := boundary (fun u => a u ∈ T)
      ⟨i,by simpa [a,hi]⟩ ⟨j,by simpa [a,hj]⟩
    let S : ↥(layer n k) := ⟨_,(in_layer _).mpr (erased t)⟩
    exact ⟨S,subset_erase.mpr ⟨sub,miss⟩,((hp S).2.2 t rfl).symm ▸ hit⟩
  · obtain ⟨s,lo,high,e⟩ := exists_subsuperset_card_eq
      (subset_union_left (s₁:=T) (s₂:=U)) le
      (le_trans (by omega : k ≤ U.card) (card_le_card subset_union_right))
    let S : ↥(layer n k) := ⟨s,(in_layer _).mpr e⟩
    have out := (hp S).2.1 (fun g => sub (Subset.trans lo g))
    exact ⟨S,lo,(mem_union.mp (high (hp S).1)).resolve_right out⟩

end
end SSM.MapCapped
#print axioms SSM.MapCapped.selector
