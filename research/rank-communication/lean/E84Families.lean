import E84Density

/-! Extract a single Boolean family from the heaviest initial state.
Union over the public cuts costs at most a factor n+1 in cardinality. -/
open Finset Filter Topology Real
noncomputable section
namespace E84.Sparse
variable {n S B : ℕ}

def familyOf (s : Finset (Ranking n)) : Family n :=
  univ.biUnion (fun t : Fin (n+1) => s.image (answer t.val))

theorem family_support (s : Finset (Ranking n)) : s ⊆ chains (familyOf s) := by
  intro σ hσ
  refine chain_iff.mpr (fun t => ?_)
  exact mem_biUnion.mpr ⟨t,mem_univ _,mem_image_of_mem _ hσ⟩

lemma family_size {s : Finset (Ranking n)} (h : Answers (atRank n) s n n B) :
    (familyOf s).card ≤ (n+1)*2^B := by
  refine card_biUnion_le.trans ?_
  have hm (t : Fin (n+1)) : (s.image (answer t.val)).card ≤ 2^B := by
    rw [← pre_rank]
    exact h t.val (Nat.le_of_lt_succ t.isLt)
  refine (sum_le_sum (fun t _ => hm t)).trans ?_
  simp

lemma family_witness (hn : 0<n) (h : Feasible n S B) :
    ∃ F : Family n, size F ≤ ((B:ℝ)+log ((n:ℝ)+1)/log 2)/n ∧
      1/power n S ≤ density F := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨a,ha,hc⟩ := thickest univ_nonempty z
  let s := univ.filter fun x => z x=a
  let F := familyOf s
  have hb : n.factorial ≤ (chains F).card*2^S := by
    apply le_trans _ (Nat.mul_le_mul_right (2^S) (card_le_card (family_support s)))
    simpa [Ranking,s,Fintype.card_perm] using hc
  have hf : (chains F).Nonempty := ha.mono (family_support s)
  have hp : F.Nonempty := by
    obtain ⟨σ,hσ⟩ := hf
    exact ⟨_,chain_iff.mp hσ 0⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨F,?_,?_⟩
  · have he := log_le_log (rpos hp) (by exact_mod_cast family_size (hz a) :
        (F.card:ℝ) ≤ ((n:ℝ)+1)*(2:ℝ)^B)
    rw [log_mul (by positivity) (by positivity),log_pow] at he
    unfold size
    apply div_le_div_of_nonneg_right _ hn'.le
    apply (div_le_iff₀ ltwo).mpr
    rw [add_mul,div_mul_cancel₀ _ ltwo.ne',add_comm]
    exact he
  · have hd : (0:ℝ)<n.factorial := by exact_mod_cast n.factorial_pos
    have h1 := log_le_log hd (by exact_mod_cast hb :
      (n.factorial:ℝ) ≤ (chains F).card * (2:ℝ)^S)
    rw [log_mul (rpos hf).ne' (by positivity),log_pow] at h1
    rw [density,if_neg hf.card_pos.ne',power,one_div,← exp_neg,exp_le_exp,
      log_div (rpos hf).ne' hd.ne',← neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [h1]) hn'.le

def attainable (σ : ℝ) := {x : ℝ | ∃ n, 0<n ∧ ∃ F : Family n, size F ≤ σ ∧ density F = x}
def best (σ : ℝ) := sSup (attainable σ)

lemma bounded (σ : ℝ) : σ/κ ∈ upperBounds (attainable σ) := by
  rintro x ⟨_,hn,F,hs,rfl⟩
  rw [le_div_iff₀ kappa_pos,mul_comm]
  exact (finite_density F hn).trans hs

lemma nonempty {σ : ℝ} (hs : 0≤σ) : (attainable σ).Nonempty :=
  ⟨_,1,by decide,∅,by simpa [size] using hs,rfl⟩

theorem best_upper {σ : ℝ} (hs : 0≤σ) : best σ ≤ σ/κ := csSup_le (nonempty hs) (bounded σ)

theorem best_lower (hn : 0<n) {σ : ℝ}
    (h : ((optimal n S:ℝ)+log ((n:ℝ)+1)/log 2)/n ≤ σ) :
    1/power n S ≤ best σ := by
  obtain ⟨F,hf,hg⟩ := family_witness hn (optimal_works n S)
  exact hg.trans (le_csSup (show BddAbove (attainable σ) from ⟨_,bounded σ⟩)
    ⟨n,hn,F,hf.trans h,rfl⟩)
end E84.Sparse
