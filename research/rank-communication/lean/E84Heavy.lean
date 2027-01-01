import E84Envelope
import E84Families

/-! Pick a single label by averaging under the boundary-aware law.
The averaging is a counting argument, not an average-case protocol. -/
open Finset Real
noncomputable section
namespace E84.Sparse
variable {k d w n : ℕ}

lemma heavy {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β]
    (p : β → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (u : α → Finset β)
    {L : ℝ} (hc : ∀ a, L ≤ ∑ i ∈ u a,p i) :
    ∃ i, (Fintype.card α:ℝ)*L ≤ ((univ.filter fun a => i ∈ u a).card:ℝ) := by
  let v := fun i => (univ.filter fun a => i ∈ u a).card
  obtain ⟨i,_,hi⟩ := exists_max_image univ v univ_nonempty
  refine ⟨i,?_⟩
  calc (Fintype.card α:ℝ)*L
    _ = ∑ _a : α,L := by simp
    _ ≤ ∑ a : α,∑ j ∈ u a,p j := sum_le_sum fun a _ => hc a
    _ = ∑ a : α,∑ j, if j∈u a then p j else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter]
      simp
    _ = ∑ j,(v j:ℝ)*p j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ j,(v i:ℝ)*p j := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi j hj) (hp j)
    _ = _ := by rw [← mul_sum,hs,mul_one]

def gain (r : Shape d) (k w : ℕ) :=
  r.A - log k - r.C / k * log 2 - (d:ℝ)*((1+log w)/w)

lemma high_mass (r : Shape d) (hk : 0<k) (hw : 0<w) {f : Fin w → Fin d}
    (hf : ∀ j, (mult f j:ℝ)=w*r.p j) (σ : Ranking (k*w)) :
    exp (((k*w:ℕ):ℝ)*gain r k w) ≤ ∑ u ∈ compatible σ f,∏ i,r.law k (u i) := by
  let cost := (k:ℝ)*w*log k+w*r.C*log 2
  have he : (w:ℝ)*r.A-(d:ℝ)*(1+log w) ≤ log (orbit f).card :=
    orbit_rate hw r.positive r.norm (fun j => (card_filter_le _ _).trans (by simp)) hf
  refine le_trans (b:=∑ _u ∈ compatible σ f,exp (-cost)) ?_ (sum_le_sum ?_)
  · rw [sum_const,nsmul_eq_mul,card_compatible,Nat.cast_pow]
    have h : (0:ℝ)<w := by exact_mod_cast hw
    have h' := rpos (orbit_ne f)
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_mul (by positivity)
      (exp_pos _).ne',log_pow,log_exp,log_exp,Nat.cast_mul]
    have eq : (k:ℝ)*w*gain r k w =
        (k:ℝ)*(w*r.A-(d:ℝ)*(1+log w))-cost := by
      have h0 : (0:ℝ)<k := by exact_mod_cast hk
      unfold gain cost
      field_simp
      ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨h,h'⟩ := r.label_cost σ a hf hk
    rw [← log_le_log_iff (exp_pos _) (prod_pos fun i _ => h i),log_exp,
      log_prod univ _ (fun i _ => (h i).ne')]
    rw [sum_neg_distrib] at h'
    exact neg_le.mp h'

lemma block_witness (r : Shape d) (hk : 0<k) (hw : 0<w) (hd : r.denom ∣ w) :
    ∃ F : Family (k*w), size F ≤
      (log (((k*w:ℕ):ℝ)+1) / log 2 + w*r.C) / ((k*w:ℕ):ℝ) ∧
      exp (gain r k w) ≤ density F := by
  classical
  letI : Nonempty (Labels k w d) := ⟨fun _ => ⟨0,by omega⟩⟩
  obtain ⟨f,hf⟩ := r.realized hd
  let p := fun u : Labels k w d => ∏ i, r.law k (u i)
  have hp : ∀ u, 0 ≤ p u := fun _ =>
    prod_nonneg fun i _ => div_nonneg (r.band_unit _ _).1 (Nat.cast_nonneg _)
  have h1 : ∑ u,p u=1 := by
    unfold p Labels
    rw [← Fintype.prod_sum (fun _ : Fin (k*w) => r.law k)]
    simp only [r.normalized_law hk,prod_const_one]
  obtain ⟨u,hu⟩ := heavy p hp h1 (fun σ : Ranking (k*w) => compatible σ f)
    (high_mass r hk hw hf)
  let v := univ.filter (fun σ : Ranking (k*w) => u∈compatible σ f)
  let F := familyOf v
  have hn : (0:ℝ)<↑(k*w:ℕ) := by exact_mod_cast Nat.mul_pos hk hw
  have ht : (0:ℝ)<↑((k*w).factorial) := by exact_mod_cast Nat.factorial_pos _
  simp only [Ranking,Fintype.card_perm,Fintype.card_fin] at hu
  have hv : v.Nonempty := card_pos.mp (by
    exact_mod_cast (mul_pos ht (exp_pos _)).trans_le hu)
  have hf' := hv.mono (family_support v)
  have hF : F.Nonempty := by
    obtain ⟨σ,hσ⟩ := hf'
    exact ⟨_,chain_iff.mp hσ 0⟩
  refine ⟨F,?_,?_⟩
  · have cap : (F.card:ℝ) ≤ (↑(k*w:ℕ)+1) * exp (w*r.C*log 2) := by
      have h2 : (F.card:ℝ) ≤ (∑ t : Fin (k*w+1),((v.image (answer t.val)).card:ℝ)) := by
        rw [← Nat.cast_sum]
        exact_mod_cast (card_biUnion_le (s:=univ) (t:=fun t : Fin (k*w+1) =>
          v.image (answer t.val)))
      refine h2.trans ((sum_le_sum (fun t _ => all_prefixes r hf v u
        (fun σ hσ => (mem_filter.mp hσ).2) t.val)).trans_eq ?_)
      simp
    apply div_le_div_of_nonneg_right _ hn.le
    apply (div_le_iff₀ ltwo).mpr
    have hz := log_le_log (rpos hF) cap
    rw [log_mul (by positivity) (by positivity),log_exp] at hz
    rw [add_mul,div_mul_cancel₀ _ ltwo.ne']
    exact hz
  · rw [density,if_neg hf'.card_pos.ne',exp_le_exp,le_div_iff₀ hn,
      le_log_iff_exp_le (div_pos (rpos hf') ht),le_div_iff₀ ht,mul_comm (gain r k w),mul_comm]
    exact hu.trans (by exact_mod_cast card_le_card (family_support v))

end E84.Sparse
