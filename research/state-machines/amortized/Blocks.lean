import Stars
noncomputable section
open Finset
namespace FDStar
variable {V : Type} [DecidableEq V] {s p : Equiv.Perm V} {col : V → Split.L}
variable {P Q : Finset (Finset V)} {R T : Finset V}

def linked (P : Finset (Finset V)) (x y : V) := ∃ B ∈ P, x ∈ B ∧ y ∈ B
def Safe (s p : Equiv.Perm V) (col : V → Split.L) (P : Finset (Finset V)) (B : Finset V) :=
  B.card ≤ 2 ∨ ∃ x y z, B = {x,y,z} ∧ col x = col y ∧
    linked P (s x) (s y) ∧ linked P (p x) (p y)

structure Good (s p : Equiv.Perm V) (col : V → Split.L)
    (R : Finset V) (P : Finset (Finset V)) : Prop where
  hit : ∀ x ∈ R, ∃ B ∈ P, x ∈ B
  sub : ∀ B ∈ P, B ⊆ R
  unique : ∀ B ∈ P, ∀ D ∈ P, ∀ x ∈ B, x ∈ D → B = D
  safe : ∀ B ∈ P, Safe s p col P B

lemma safe_mono {B : Finset V} (h : Safe s p col P B) (hsub : P ⊆ Q) :
    Safe s p col Q B := by
  rcases h with h|⟨x,y,z,rfl,he,⟨a,ha,ia⟩,⟨c,hc,ic⟩⟩
  · exact .inl h
  · exact .inr ⟨x,y,z,rfl,he,⟨a,hsub ha,ia⟩,⟨c,hsub hc,ic⟩⟩

lemma separate (a : Good s p col R P) (b : Good s p col T Q) (h : Disjoint R T) :
    Good s p col (R ∪ T) (P ∪ Q) := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with h1|h1
    · obtain ⟨B,hb,he⟩ := a.hit x h1; exact ⟨_,mem_union_left _ hb,he⟩
    · obtain ⟨B,hb,he⟩ := b.hit x h1; exact ⟨_,mem_union_right _ hb,he⟩
  · intro B hb
    rcases mem_union.mp hb with h1|h1
    · exact (a.sub B h1).trans subset_union_left
    · exact (b.sub B h1).trans subset_union_right
  · intro B hb D hd x hx hx'
    rcases mem_union.mp hb with h1|h1 <;> rcases mem_union.mp hd with h2|h2
    · exact a.unique _ h1 _ h2 _ hx hx'
    · exact (disjoint_left.mp h (a.sub _ h1 hx) (b.sub _ h2 hx')).elim
    · exact (disjoint_left.mp h (a.sub _ h2 hx') (b.sub _ h1 hx)).elim
    · exact b.unique _ h1 _ h2 _ hx hx'
  · intro B hb
    rcases mem_union.mp hb with h1|h1
    · exact safe_mono (a.safe _ h1) subset_union_left
    · exact safe_mono (b.safe _ h1) subset_union_right

lemma tiny (h : R.card ≤ 2) : Good s p col R {R} := by
  constructor
  · exact fun _ hx => ⟨_,mem_singleton_self _,hx⟩
  · simp
  · simp
  · simpa using (show Safe s p col {R} R from Or.inl h)

lemma pairs (s p : Equiv.Perm V) (col : V → Split.L) (R : Finset V) :
    ∃ P, Good s p col R P ∧ 2*P.card ≤ R.card + 1 := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : 1 < R.card
    · obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show 2 ≤ R.card from h)
      have he := card_sdiff_add_card_eq_card hb
      obtain ⟨P,hp,hl⟩ := ih (R \ B) (ssubset_iff_of_subset sdiff_subset |>.mpr (by
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
        exact ⟨x,hb hx,by simp [hx]⟩))
      have hg := separate hp (tiny hc.le) disjoint_sdiff_self_left
      rw [sdiff_union_of_subset hb] at hg
      exact ⟨_,hg,by have ht := card_union_le P {B}; rw [card_singleton] at ht; omega⟩
    · by_cases h0 : R = ∅
      · subst R; exact ⟨∅,by constructor <;> simp,by simp⟩
      · have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
        exact ⟨_,tiny (by omega),by rw [card_singleton]; omega⟩

lemma prepend {B : Finset V} (H : Good s p col R P) (hd : Disjoint B R)
    (hs : Safe s p col (insert B P) B) : Good s p col (B ∪ R) (insert B P) := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact ⟨_,mem_insert_self _ _,h⟩
    · obtain ⟨C,hc,hx⟩ := H.hit _ h; exact ⟨C,mem_insert_of_mem hc,hx⟩
  · intro C hc
    rcases mem_insert.mp hc with rfl|h
    · exact subset_union_left
    · exact (H.sub _ h).trans subset_union_right
  · intro C hc D hd' x hx hy
    rcases mem_insert.mp hc with rfl|h1 <;> rcases mem_insert.mp hd' with rfl|h2
    · rfl
    · exact (disjoint_left.mp hd hx (H.sub _ h2 hy)).elim
    · exact (disjoint_left.mp hd hy (H.sub _ h1 hx)).elim
    · exact H.unique _ h1 _ h2 _ hx hy
  · intro C hc
    rcases mem_insert.mp hc with rfl|h
    · exact hs
    · exact safe_mono (H.safe _ h) (subset_insert _ _)
end FDStar
