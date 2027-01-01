import Count
noncomputable section
open Finset FDBlock
namespace FDStar
variable {V S : Type} [Fintype V] [DecidableEq V] [DecidableEq S]
def live (z : V → S) := univ.image z
def select (z : V → S) (T : Finset S) := univ.filter fun x => z x ∈ T
def heavy (z : V → S) (m : ℕ) := (live z).filter fun i => m ≤ (cell z i).card
def tailSum (z : V → S) (a : ℕ) := ∑ i ∈ live z, ((cell z i).card - a)

omit [DecidableEq V] in
lemma cut_step (z : V → S) (a : ℕ) :
    a * (heavy z (2*a)).card + tailSum z (2*a) ≤ tailSum z a := by
  have ht : a * (heavy z (2*a)).card =
      ∑ i ∈ live z, if 2*a ≤ (cell z i).card then a else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm];rfl
  rw [ht,tailSum,tailSum,← sum_add_distrib]
  exact sum_le_sum (by intros; split <;> omega)

omit [DecidableEq V] in
lemma find_cut (z : V → S) (k E : ℕ) (h : Fintype.card V < k*E) :
    ∃ m, 1 ≤ m ∧ m ≤ 2^k ∧ m * (heavy z m).card ≤ 2*E := by
  apply Classical.byContradiction
  intro hn
  have hh (i : ℕ) (hi : i ≤ k) : i*E + tailSum z (2^i) ≤ Fintype.card V := by
    induction i with
    | zero =>
      have ha := sum_card_fiberwise_eq_card_filter univ (live z) z
      have hb := ha.le.trans (card_le_univ _)
      rw [zero_mul,zero_add]
      unfold tailSum
      apply le_trans _ hb
      refine sum_le_sum fun i _ => ?_
      have he : cell z i = univ.filter (fun x => z x = i) := by ext; simp
      rw [he]; exact Nat.sub_le _ _
    | succ i ih =>
      have ht : 2*E < 2^(i+1) * (heavy z (2^(i+1))).card :=
        lt_of_not_ge fun hg => hn ⟨_,Nat.one_le_pow _ _ (by decide),
          Nat.pow_le_pow_right (by decide : 0 < 2) hi,hg⟩
      rw [pow_succ',mul_assoc] at ht
      rw [pow_succ',Nat.succ_mul]
      have := cut_step z (2^i)
      specialize ih (by omega)
      omega
  have := hh k le_rfl
  omega

def follows (z : V → S) (p : Equiv.Perm V) :=
  ∃ row : S → Bit → S, ∃ e : V → Bit, ∀ x, z (p x) = row (z x) (e x)

lemma exits (z : V → S) (m : ℕ) {p : Equiv.Perm V} (h : follows z p) :
    ((select z (heavy z m)).image p \ select z (heavy z m)).card ≤
      2 * (m * (heavy z m).card) := by
  obtain ⟨r,e,hr⟩ := h
  let T := heavy z m
  let R := select z T
  let B := ((T ×ˢ (univ : Finset Bit)).image (fun a => r a.1 a.2)) \ T
  have hs : R.image p \ R ⊆ B.biUnion (cell z) := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
    refine mem_biUnion.mpr ⟨z (p x),mem_sdiff.mpr ⟨?_,fun ha =>
      h2 (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩,by simp⟩
    exact mem_image.mpr ⟨(z x,e x), mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩,(hr x).symm⟩
  have hm (i) (hi : i ∈ B) : (cell z i).card ≤ m := by
    by_cases hc : 0 < (cell z i).card
    · obtain ⟨x,hx⟩ := card_pos.mp hc
      have ht := (mem_sdiff.mp hi).2
      exact le_of_not_ge fun hh => ht (mem_filter.mpr ⟨mem_image.mpr
        ⟨x,mem_univ _,mem_cell.mp hx⟩,hh⟩)
    · omega
  have hb : B.card ≤ T.card * 2 :=
    (card_le_card sdiff_subset).trans (card_image_le.trans (by simp [Bit]))
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul B _ m hm).trans
    ((Nat.mul_le_mul_right m hb).trans (by unfold T; exact le_of_eq (by ring))))

omit [Fintype V] in
lemma enters (R : Finset V) (p : Equiv.Perm V) :
    (R \ R.image p).card = (R.image p \ R).card := by
  have h1 := card_sdiff_add_card R (R.image p)
  have h2 := card_sdiff_add_card (R.image p) R
  rw [union_comm,card_image_of_injective _ p.injective] at h1
  omega

end FDStar
