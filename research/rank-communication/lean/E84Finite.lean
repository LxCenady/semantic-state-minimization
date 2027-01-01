import E84Converse

open Finset Real
noncomputable section
namespace E84

variable {α : Type*} {K n B S : ℕ} {p : ℕ → ℝ} {s : Finset α} {X : ℕ → α → ℕ}

def Answers (X : ℕ → α → ℕ) (s : Finset α) (n K B : ℕ) :=
  ∀ j ≤ K, (s.image (pre (bin X j) n)).card ≤ 2^B

/-- Capacities, not a restriction to a specific arrangement of stored bits.
An arbitrary function selects the initial state; the answer may have a
different codebook for each request and each state. -/
def Can (X : ℕ → α → ℕ) (s : Finset α) (n K S B : ℕ) :=
  ∃ z : α → Fin (2^S), ∀ a, Answers X (s.filter (fun x => z x=a)) n K B

lemma log_bound {v : ℕ} (hv : 0 < v) (h : v ≤ 2^B) :
    log v ≤ (B:ℝ)*log 2 := by
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast hv) (by exact_mod_cast h)

lemma endpoints (h : TypeClass X s n K p) {j : ℕ} (hj : j = 0 ∨ j=K) :
    (s.image (pre (bin X j) n)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  refine pre_iff.mpr fun i hi => ?_
  rcases hj with rfl|rfl
  · simp [bin,cut]
  · simp [bin,cut,h.letters x hx i hi,h.letters y hy i hi]

lemma read_cap (h : TypeClass X s n K p) (hs : s.Nonempty) (hB : Answers X s n K B) :
    grid K p (bill s X n) ≤
      (s.card:ℝ)*B * (1 - (p 0 + p (K-1))/2) := by
  rw [← grid_cap h.kpos h.total,← grid_scale]
  refine grid_mono (fun j hj => (h.pos j hj).le) fun j hj => ?_
  refine (read_steps hs (bin X j) n).trans ((div_le_iff₀ ltwo).mpr ?_)
  have hv := (hs.image (pre (bin X j) n)).card_pos
  by_cases he : j=0 ∨ j=K
  · have hc : (s.image (pre (bin X j) n)).card = 1 := le_antisymm (endpoints h he) hv
    simp [cap,he,hc]
  · simp only [cap,if_neg he,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_bound hv (hB j hj)) (rpos hs).le

def volumeCost (K n B : ℕ) (p : ℕ → ℝ) : ℝ :=
  (1 - (p 0 + p (K-1))/2)*B/n + (∑ j ∈ range K, p j * p j)/(2*log 2)

lemma tangent_capacity (h : TypeClass X s n K p) (hs : s.Nonempty) (hB : Answers X s n K B)
    {t : ℝ} (ht : 0 < t) :
    log κ + log t + 1 + log s.card / n + (∑ j ∈ range K, p j * log (p j))
      ≤ t * volumeCost K n B p := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.npos
  have hc := read_cap h hs hB
  have ha := aggregate h ht
  apply le_of_mul_le_mul_left _ (mul_pos (rpos hs) hn)
  unfold volumeCost
  rw [mul_add,mul_add,mul_assoc _ (n:ℝ) (log _ / _),mul_div_cancel₀ _ hn.ne']
  apply ha.trans
  rw [mul_left_comm _ t]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [mul_add]
  apply add_le_add
  · rw [mul_assoc (s.card:ℝ) (n:ℝ), mul_div_cancel₀ _ hn.ne']
    linarith only [hc]
  · exact (mul_div_assoc _ _ _).le

theorem one_state (h : TypeClass X s n K p) (hs : s.Nonempty) (hB : Answers X s n K B) :
    κ * exp (log s.card / n + ∑ j ∈ range K, p j * log (p j)) ≤ volumeCost K n B p := by
  let u := log s.card / n + ∑ j ∈ range K, p j * log (p j)
  have e := tangent_capacity h hs hB (exp_pos (-(log κ+u)))
  rw [log_exp,exp_neg,exp_add,exp_log kappa_pos,inv_mul_eq_div] at e
  change κ * exp u ≤ _
  apply (one_le_div (mul_pos kappa_pos (exp_pos u))).mp
  dsimp only [u] at e ⊢
  linarith only [e]

lemma thickest {β : Type*} [DecidableEq β] [Fintype β] (hs : s.Nonempty) (z : α → β) :
    ∃ b, (s.filter fun x => z x = b).Nonempty ∧
      s.card ≤ (s.filter fun x => z x=b).card * Fintype.card β := by
  obtain ⟨b,hb,hm⟩ := exists_max_image (s.image z)
    (fun a => (s.filter fun x => z x=a).card) (hs.image z)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  refine ⟨z x,⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩, ?_⟩
  exact (card_le_mul_card_image_of_maps_to (fun a ha => mem_image_of_mem z ha) _ hm).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))

def defect (W n K : ℕ) (p : ℕ → ℝ) :=
  (-(n:ℝ)*(∑ j ∈ range K, p j * log (p j)) - log W) / log 2

/-- E84, (1) in natural exponential form. D uses the actual support size,
so the statement also applies to any subset of a fixed type. -/
theorem finite_converse (h : TypeClass X s n K p) (hs : s.Nonempty)
    (hc : Can X s n K S B) :
    κ * exp (- ((S:ℝ) + defect s.card n K p) * log 2 / n)
     - (∑ j ∈ range K, p j * p j)/(2*log 2) ≤
      (1 - (p 0 + p (K-1))/2)*B/n := by
  obtain ⟨z,hz⟩ := hc
  obtain ⟨a,ha,hc⟩ := thickest hs z
  rw [Fintype.card_fin] at hc
  have h1 := log_le_log (rpos hs) (Nat.cast_le (α:=ℝ) |>.mpr hc)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (rpos ha).ne' (by positivity),log_pow] at h1
  have hn : (0:ℝ) < n := by exact_mod_cast h.npos
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (one_state (h.restrict (filter_subset _ _)) ha (hz a))
  apply mul_le_mul_of_nonneg_left _ kappa_pos.le
  apply exp_le_exp.mpr
  unfold defect
  rw [neg_mul,add_mul,div_mul_cancel₀ _ ltwo.ne']
  rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [h1]
end E84
