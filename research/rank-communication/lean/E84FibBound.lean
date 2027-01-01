import E84Chains
open Finset
open scoped Classical
noncomputable section
namespace E84
variable {n t : ℕ} {s : Finset (Ranking n)} {X Y : Finset (Fin n)}

/-- With a fixed final set, the history is determined by the preceding history. -/
lemma fixed_last (h : (s.image (node (t+1))).card ≤ 1) :
    total s (t+1) ≤ total s t := by
  have he : Set.InjOn (crop (n:=n) t) ↑(paths s (t+1)) := by
    intro x hx y hy hxy
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
    obtain ⟨τ,hτ,rfl⟩ := mem_image.mp hy
    rw [crop_steps,crop_steps] at hxy
    refine stepseq_iff.mpr fun i hi => ?_
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact card_le_one.mp h _ (mem_image_of_mem _ hσ) _ (mem_image_of_mem _ hτ)
    · exact stepseq_iff.mp hxy _ (Nat.le_of_lt_succ hi)
  unfold total
  rw [← card_image_iff.mpr he]
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hy
  rw [crop_steps]
  exact mem_image_of_mem _ hσ

def within (s : Finset (Ranking n)) (t : ℕ) (X : Finset (Fin n)) :=
  s.filter fun σ => node t σ=X

lemma within_bound (s : Finset (Ranking n)) (t : ℕ) (X : Finset (Fin n)) :
    total (within s (t+1) X) (t+1) ≤ total (within s (t+1) X) t := by
  apply fixed_last
  refine card_le_one.mpr (fun x hx y hy => ?_)
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
  obtain ⟨τ,hτ,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hσ).2.trans (mem_filter.mp hτ).2.symm

lemma overlap (he : X≠Y) (ht : t+2≤n) (s : Finset (Ranking n)) :
    (paths (within s (t+2) X) (t+1) ∩ paths (within s (t+2) Y) (t+1)).card ≤ total s t := by
  let A := paths (within s (t+2) X) (t+1) ∩ paths (within s (t+2) Y) (t+1)
  have aux (x) (hx : x ∈ A) :
      ∃ σ ∈ s, steps (t+1) σ=x ∧ (node (t+1) σ ⊆ Y) ∧ node (t+2) σ=X ∧ Y.card=t+2 := by
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp a
    obtain ⟨τ,hτ,h⟩ := mem_image.mp b
    have e := (mem_filter.mp hτ).2
    refine ⟨σ,(mem_filter.mp hσ).1,rfl,?_,(mem_filter.mp hσ).2,e ▸ node_card τ ht⟩
    rw [← stepseq_iff.mp h _ le_rfl,← e]
    exact node_mono τ (Nat.le_succ _)
  refine card_le_card_of_injOn (crop t) ?_ ?_
  · intro x hx
    obtain ⟨σ,hσ,rfl,-⟩ := aux x hx
    rw [crop_steps]
    exact mem_image_of_mem _ hσ
  · intro x hx y hy hxy
    obtain ⟨σ,_,rfl,hσ,hx',hcard⟩ := aux x hx
    obtain ⟨τ,_,rfl,hτ,hy',_⟩ := aux y hy
    rw [crop_steps,crop_steps] at hxy
    refine stepseq_iff.mpr fun i hi => ?_
    rcases Nat.eq_or_lt_of_le hi with rfl|hi
    · exact common_parent (t:=t+1) he (hx' ▸ node_card σ ht) hcard
        (node_card σ (by omega)) (node_card τ (by omega))
        (hx' ▸ node_mono σ (Nat.le_succ _)) hσ
        (hy' ▸ node_mono τ (Nat.le_succ _)) hτ
    exact stepseq_iff.mp hxy _ (Nat.le_of_lt_succ hi)

theorem paths_fib (hw : Width s 2) (ht : t+2≤n) :
    total s (t+2) ≤ total s t + total s (t+1) := by
  have h := hw (t+2) ht
  by_cases ha : (s.image (node (t+2))).card ≤ 1
  · exact (fixed_last ha).trans (Nat.le_add_left _ _)
  obtain ⟨X,hX,Y,hY,hne⟩ := one_lt_card.mp (lt_of_not_ge ha)
  have hu : ({X,Y} : Finset _) = s.image (node (t+2)) :=
    eq_of_subset_of_card_le (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact hX
      · rw [mem_singleton.mp hi];exact hY) (by simpa [hne] using h)
  have hd : within s (t+2) X ∪ within s (t+2) Y = s := by
    rw [within,within,← filter_or]
    exact filter_true_of_mem (fun σ hσ => by
      have hx := mem_image_of_mem (node (t+2)) hσ
      rw [← hu] at hx
      simpa using hx)
  have hlo := within_bound s (t+1) X
  have hhi := within_bound s (t+1) Y
  have had := card_union_add_card_inter (paths (within s (t+2) X) (t+1))
     (paths (within s (t+2) Y) (t+1))
  have he := overlap hne ht s
  have hs := card_union_le (paths (within s (t+2) X) (t+2)) (paths (within s (t+2) Y) (t+2))
  unfold total paths at *
  rw [← image_union,hd] at had hs
  simp only [show t+1+1=t+2 from rfl] at hlo hhi
  omega


lemma paths_count (hw : Width s 2) (ht : t≤n) : total s t ≤ Nat.fib (t+2) := by
  induction t using Nat.twoStepInduction with
  | zero =>
    have ha : (s.image (steps 0)).card ≤ 1 := by
      refine card_le_one.mpr (fun a ha b hb => ?_)
      obtain ⟨σ,_,rfl⟩ := mem_image.mp ha
      obtain ⟨τ,_,rfl⟩ := mem_image.mp hb
      exact stepseq_iff.mpr (by intro i hi;rw [show i=0 by omega];simp)
    exact ha
  | one =>
    refine le_trans ?_ (hw 1 ht)
    apply card_le_card_of_surjOn (fun x : Finset (Fin n) => fun i : ℕ => if i=1 then x else ∅)
    intro a ha
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp ha
    refine ⟨node 1 σ,mem_image_of_mem _ hσ,?_⟩
    funext i
    by_cases hi : i≤1
    · rcases Nat.eq_or_lt_of_le hi with h|h
      · simp [steps,h]
      · simp [steps,show i=0 by omega]
    simp [steps,hi,show i≠1 by omega]
  | more t h0 h1 =>
    rw [Nat.fib_add_two (n:=t+2)]
    exact (paths_fib hw ht).trans (Nat.add_le_add (h0 (by omega)) (h1 (by omega)))

theorem one_bit_bound (hw : Width s 2) : s.card ≤ Nat.fib (n+1) := by
  have h := paths_count (t:=n-1) hw (by omega)
  unfold total paths at h
  rw [card_image_of_injective _ (full_inj (by omega))] at h
  cases n with
  | zero => exact h
  | succ n => exact h

end E84
