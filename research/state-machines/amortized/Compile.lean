import Tensor
import Cover

/-! The fixed specification is chosen before batching. -/
noncomputable section
open Finset Real FDRelation
namespace FDBlock
variable {X A S Y : Type} {m q r : ℕ}

def batch (f : X → A → X) (x : Fin m → X) (a : Fin m → A) := fun k => f (x k) (a k)
def read (o : X → Y) (x : Fin m → X) := fun k => o (x k)
def Canon (f : X → A → X) (o : X → Y) (q : ℕ) (z : X → S) (ρ : S → Y) :=
  Covered f o ρ q (fun s x => z x = s)

lemma listRow (D : Finset S) (s : S) (h : D.card ≤ q) :
    ∃ row : Fin q → S, ∀ v ∈ D, ∃ i, v = row i := by
  classical
  let row (i : Fin q) := if hi : i.val < D.card then
      (D.equivFin.symm ⟨i.val,hi⟩).val else s
  refine ⟨row,fun v hv => ?_⟩
  let w : ↥D := ⟨v,hv⟩
  exact ⟨Fin.castLE h (D.equivFin w), by
    simp only [row, Fin.coe_castLE, dif_pos (D.equivFin w).isLt, Fin.eta,
      Equiv.symm_apply_apply]; rfl⟩

section Row
variable [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
def extra (D : Finset S) (ρ : S → Y) :=
  univ.filter fun v => v ∉ D ∧ ρ v ∈ D.image ρ

lemma extra_le (D : Finset S) {ρ : S → Y} (sur : Function.Surjective ρ)
    (hr : Fintype.card S ≤ Fintype.card Y + r) : (extra D ρ).card ≤ r := by
  have he : (univ \ extra D ρ).image ρ = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨v,rfl⟩ := sur y
    by_cases h : ρ v ∈ D.image ρ
    · obtain ⟨w,hw,he⟩ := mem_image.mp h
      exact mem_image.mpr ⟨w, by simp [extra, hw], he⟩
    · exact mem_image.mpr ⟨v, by simp only [mem_sdiff,mem_univ, extra,mem_filter,h,and_false,not_false_eq_true,and_self],rfl⟩
  have h1 : Fintype.card Y ≤ (univ \ extra D ρ).card :=
    by simpa only [he,card_univ] using (card_image_le (s := univ \ extra D ρ) (f := ρ))
  have h2 := card_sdiff_add_card_eq_card (subset_univ (extra D ρ))
  rw [card_univ] at h2
  omega

def price (D : Finset S) (ρ : S → Y) (v : S) : ℝ :=
  (if v ∈ D then 1 else 0) + (if v ∈ extra D ρ then 1 else 0) / 2

lemma price_le (D : Finset S) (hd : D.card ≤ q) {ρ : S → Y}
    (sur : Function.Surjective ρ) (hr : Fintype.card S ≤ Fintype.card Y + r) :
    ∑ v, price D ρ v ≤ (q : ℝ) + r/2 := by
  have ef (E : Finset S) : univ.filter (fun v => v ∈ E) = E := by ext; simp
  simp only [price, sum_add_distrib, ← sum_div, sum_boole, ef]
  exact add_le_add (Nat.cast_le.mpr hd)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (extra_le D sur hr)) (by norm_num))

omit [Fintype Y] in
lemma pays (D B : Finset S) (ρ : S → Y) (v : S) (hv : v ∈ B)
    (h : ∃ u ∈ D, u ∈ B ∧ ρ u = ρ v) : 1 ≤ B.card * price D ρ v := by
  obtain ⟨u,hu,hu',he⟩ := h
  by_cases hd : v ∈ D
  · have hc : (1 : ℝ) ≤ B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨v,hv⟩)
    simpa [price, hd, extra] using hc
  · have h1 : v ∈ extra D ρ := mem_filter.mpr ⟨mem_univ _,hd,mem_image.mpr ⟨u,hu,he⟩⟩
    have h2 : 2 ≤ B.card := one_lt_card.mpr ⟨u,hu',v,hv,fun e => hd (e ▸ hu)⟩
    have h3 : (2 : ℝ) ≤ B.card := by exact_mod_cast h2
    simp only [price, if_neg hd, if_pos h1, zero_add]
    linarith
end Row

theorem compile [Fintype X] [Fintype S] [Fintype A] [Fintype Y]
    {f : X → A → X} {o : X → Y} {ρ : S → Y} {C : S → X → Prop}
    (sur : Function.Surjective o) (H : Covered f o ρ q C)
    (hr : Fintype.card S ≤ Fintype.card Y + r) (hq : 1 ≤ q)
    (hm : 0 < m) {cap : ℕ}
    (hc : overhead (Fintype.card X) (Fintype.card (S × A)) * m *
        ((q : ℝ) + r/2)^m ≤ cap) :
    ∃ z : (Fin m → X) → (Fin m → S), Canon (batch f) (read o) cap z (read ρ) := by
  classical
  have sr : Function.Surjective ρ := by
    intro y
    obtain ⟨x,rfl⟩ := sur y
    obtain ⟨s,hs⟩ := H.1 x
    exact ⟨s,H.2.1 s x hs⟩
  choose d hd using H.2.2
  let D (j : S × A) := univ.image (d j.1 j.2)
  let B (x : X) := univ.filter (fun s => C s x)
  let E (j : S × A) (x : X) := ∃ u ∈ D j, C u x
  have hw (j : S × A) (v) : 0 ≤ price (D j) ρ v := by unfold price; split_ifs <;> norm_num
  have hs (j) : ∑ v, price (D j) ρ v ≤ (q : ℝ) + r/2 :=
    price_le _ (le_trans card_image_le (by simp)) sr hr
  have hp (j x) (e : E j x) (v) (hv : v ∈ B x) : 1 ≤ (B x).card * price (D j) ρ v := by
    obtain ⟨u,hu,h⟩ := e
    exact pays _ _ _ _ hv ⟨u,hu,mem_filter.mpr ⟨mem_univ _,h⟩,
      (H.2.1 u x h).trans (H.2.1 v x (mem_filter.mp hv).2).symm⟩
  have hb (x) : (B x).Nonempty := by
    obtain ⟨s,hs⟩ := H.1 x
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hW : 1 ≤ (q : ℝ) + r/2 :=
    le_add_of_le_of_nonneg (by exact_mod_cast hq) (by positivity)
  obtain ⟨z,hz,hl⟩ := tensor B E (fun j => price (D j) ρ) hW hb hw hs hp m hm
  refine ⟨z,fun x => ⟨_,rfl⟩,?_,?_⟩
  · rintro _ x rfl
    exact funext fun k => H.2.1 _ _ (mem_filter.mp (hz x k)).2
  · intro s a
    let j := fun k => (s k,a k)
    obtain ⟨row,hrw⟩ := listRow (outputs z (together E) j) s (Nat.cast_le.mp ((hl j).trans hc))
    refine ⟨row,fun x h => hrw _ (output_mem.mpr ⟨batch f x a,?_,rfl⟩)⟩
    intro k
    have hh : C (s k) (x k) := by rw [← h]; exact (mem_filter.mp (hz x k)).2
    obtain ⟨i,hi⟩ := hd _ (a k) _ hh
    exact ⟨_,mem_image_of_mem _ (mem_univ i),hi⟩

#print axioms compile
end FDBlock
