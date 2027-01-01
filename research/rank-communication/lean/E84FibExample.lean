import E84FibBound
open Finset Equiv
noncomputable section
namespace E84
variable {n t : ℕ}

/-- Disjoint swaps of immediate neighbors have displacement at most one. -/
def close (n : ℕ) : Finset (Ranking n) :=
  univ.filter fun σ => ∀ i, (σ i).val ≤ i.val+1 ∧ i.val ≤ (σ i).val+1

lemma close_width (n : ℕ) : Width (close n) 2 := by
  classical
  intro t ht
  let flag := fun X : Finset (Fin n) => decide (∃ i ∈ X, i.val+1=t)
  have he : Set.InjOn flag ↑((close n).image (node t)) := by
    intro x hx y hy hxy
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
    obtain ⟨τ,hτ,rfl⟩ := mem_image.mp hy
    have hiff : (∃ i ∈ node t σ, i.val+1=t) ↔ ∃ i ∈ node t τ, i.val+1=t := by
      simpa only [flag,decide_eq_decide] using hxy
    have hu : ∀ i : Fin n, i.val≠t → (i ∈ node t σ ↔ i ∈ node t τ) := by
      intro i hi
      by_cases hi' : i.val+1=t
      · have eq (π : Ranking n) : (∃ j ∈ node t π,j.val+1=t) ↔ i ∈ node t π := by
          refine ⟨?_,fun h => ⟨i,h,hi'⟩⟩
          rintro ⟨j,hj,he⟩
          rwa [show i=j by apply Fin.ext;omega]
        exact (eq σ).symm.trans (hiff.trans (eq τ))
      have hs := (mem_filter.mp hσ).2 i
      have hr := (mem_filter.mp hτ).2 i
      rw [node_mem,node_mem]
      omega
    by_cases hsub : node t σ ⊆ node t τ
    · exact eq_of_subset_of_card_le hsub (by rw [node_card σ ht,node_card τ ht])
    obtain ⟨i,hi,hh⟩ := not_subset.mp hsub
    have hit : i.val=t := by_contra fun h => hh ((hu i h).mp hi)
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [node_card σ ht,node_card τ ht])
    intro j hj
    by_cases h : j.val=t
    · rwa [show j=i from Fin.ext (h.trans hit.symm)]
    exact (hu j h).mpr hj
  rw [← card_image_iff.mpr he]
  exact (card_le_univ _).trans (by simp)

def fixEnd (σ : Ranking n) : Ranking (n+1) :=
  σ.extendDomain (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective n))

@[simp] lemma fix_old (σ : Ranking n) (i : Fin n) :
    fixEnd σ i.castSucc = (σ i).castSucc :=
  σ.extendDomain_apply_image (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective n)) i

@[simp] lemma fix_last (σ : Ranking n) : fixEnd σ (Fin.last n) = Fin.last n := by
  apply σ.extendDomain_apply_not_subtype
  rintro ⟨i,hi⟩
  exact Fin.castSucc_ne_last i hi

lemma fix_inj (n : ℕ) : Function.Injective (fixEnd (n:=n)) := by
  intro σ τ h
  refine Equiv.ext (fun i => Fin.castSucc_injective _ ?_)
  simpa only [fix_old] using DFunLike.congr_fun h i.castSucc

lemma fix_close {σ : Ranking n} (h : σ ∈ close n) : fixEnd σ ∈ close (n+1) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simpa using (mem_filter.mp h).2 i

def swapEnd (σ : Ranking n) : Ranking (n+2) :=
  (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc).trans (fixEnd (fixEnd σ))

lemma swap_inj (n : ℕ) : Function.Injective (swapEnd (n:=n)) := by
  intro σ τ h
  apply fix_inj n
  apply fix_inj (n+1)
  apply Equiv.ext
  intro i
  have he := DFunLike.congr_fun h (Equiv.swap (Fin.last (n+1)) (Fin.last n).castSucc i)
  simpa [swapEnd] using he

@[simp] lemma swap_last (σ : Ranking n) :
    swapEnd σ (Fin.last (n+1)) = (Fin.last n).castSucc := by simp [swapEnd]

lemma swap_close {σ : Ranking n} (h : σ ∈ close n) : swapEnd σ ∈ close (n+2) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => simp;omega
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp [swapEnd];omega
    | cast i =>
      have ha : i.castSucc.castSucc ≠ (Fin.last n).castSucc :=
        fun he => Fin.castSucc_ne_last i (Fin.castSucc_injective _ he)
      rw [swapEnd,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _) ha]
      simpa using (mem_filter.mp h).2 i


lemma close_nonempty (n : ℕ) : (close n).Nonempty := by
  exact ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _, by simp⟩⟩

lemma close_big (n : ℕ) : Nat.fib (n+1) ≤ (close n).card := by
  induction n using Nat.twoStepInduction with
  | zero => exact (close_nonempty 0).card_pos
  | one => exact (close_nonempty 1).card_pos
  | more n h0 h1 =>
    have hd : Disjoint ((close n).image swapEnd) ((close (n+1)).image fixEnd) := by
      refine disjoint_left.mpr (fun σ hs ht => ?_)
      obtain ⟨a,_,rfl⟩ := mem_image.mp hs
      obtain ⟨b,_,he⟩ := mem_image.mp ht
      have hu := DFunLike.congr_fun he (Fin.last (n+1))
      rw [fix_last,swap_last] at hu
      exact Fin.castSucc_ne_last _ hu.symm
    have he : ((close n).image swapEnd) ∪ ((close (n+1)).image fixEnd) ⊆ close (n+2) := by
      intro σ h
      rcases mem_union.mp h with h|h
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact swap_close ha
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact fix_close ha
    have hu := card_le_card he
    rw [card_union_of_disjoint hd,card_image_of_injective _ (swap_inj _),
      card_image_of_injective _ (fix_inj _)] at hu
    rw [Nat.fib_add_two (n:=n+1)]
    exact (Nat.add_le_add h0 h1).trans hu

/-- A sharp single-fiber theorem. This does not assert a tiling by such fibers. -/
theorem one_bit_exact (n : ℕ) :
    Width (close n) 2 ∧ (close n).card=Nat.fib (n+1) ∧
      ∀ s : Finset (Ranking n), Width s 2 → s.card ≤ (close n).card :=
  ⟨close_width n,le_antisymm (one_bit_bound (close_width n)) (close_big n),
    fun _ h => (one_bit_bound h).trans (close_big n)⟩

theorem one_bit_states {S : ℕ} (h : Feasible n S 1) :
    Nat.factorial n ≤ 2^S * Nat.fib (n+1) := by
  obtain ⟨z,hz⟩ := h
  have he (a : Fin (2^S)) (_ : a ∈ univ) :
      (univ.filter (fun σ => z σ=a)).card ≤ Nat.fib (n+1) := by
    refine one_bit_bound (fun t ht => ?_)
    have e := hz a t ht
    rw [pre_rank,pow_one] at e
    rw [node_count]
    exact e
  have hu := card_le_mul_card_image_of_maps_to (s:=univ) (t:=univ)
    (f:=z) (fun _ _ => mem_univ _) _ he
  simpa [Ranking,Fintype.card_perm,Nat.mul_comm] using hu

end E84
