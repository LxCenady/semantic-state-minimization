import Family
noncomputable section
open Finset Real
namespace FDBlock
open Letter
def bitsLog (x : ℝ) := log x / log 2
def u (b r : ℕ) := bitsLog (1 + (r : ℝ) / (2:ℝ)^b)
def dense (b r : ℕ) := min b ⌊u b r⌋₊
def D (b r : ℕ) : ℝ :=
  if r < 2^b then (r : ℝ) / (2:ℝ)^b else (dense b r : ℝ)
def overheadBits (b r : ℕ) := bitsLog (1 + (r : ℝ) / (2 * (2:ℝ)^b))
variable {b r : ℕ}

lemma mask_size {d b : ℕ} (hd : d ≤ b) : ∃ a : Word b, (active a).card = d := by
  obtain ⟨T,_,h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin b))) (by simpa using hd)
  refine ⟨fun k => decide (k ∈ T),?_⟩
  have ht : active (fun k : Fin b => decide (k ∈ T)) = T := by ext; simp [active]
  rw [ht,h]

lemma dense_fits (b r : ℕ) : (2^b : ℕ) * (2^dense b r - 1) ≤ r := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hq : 0 < (2 : ℝ)^b := by positivity
  have hu : 0 ≤ u b r := div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) h2.le
  have h : (dense b r : ℝ) ≤ u b r :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hu)
  have h1 : (2 : ℝ)^dense b r ≤ 1 + r / (2:ℝ)^b := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    exact (le_div_iff₀ h2).mp h
  have h' := (le_div_iff₀ hq).mp (show (2:ℝ)^dense b r - 1 ≤ r / (2:ℝ)^b by linarith)
  rw [mul_comm]
  exact_mod_cast (show ((2^dense b r - 1 : ℕ) : ℝ) * ↑(2^b : ℕ) ≤ (r : ℝ) by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat]
    exact h')

theorem choose_gate (hb : 0 < b) (r : ℕ) :
    ∃ g : Gate b, excess g ≤ r ∧ gain g = D b r := by
  classical
  have hq : Fintype.card (Word b) = 2^b := by simp [Word,Fintype.card_fun]
  rw [D]
  split
  · next hr =>
    obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset (Word b)))
      (n := r) (by rw [card_univ,hq]; exact hr.le)
    obtain ⟨a,ha⟩ := mask_size hb
    obtain ⟨z,hz⟩ := mask_size (Nat.zero_le b)
    let g (i : Word b) := if i ∈ T then a else z
    have hT : univ.filter (fun i => i ∈ T) = T := by ext; simp
    have h1 (i) : 2^(active (g i)).card - 1 = if i ∈ T then (1 : ℕ) else 0 := by
      unfold g; split <;> simp [ha,hz]
    have h2 (i) : ((active (g i)).card : ℝ) = if i ∈ T then 1 else 0 := by
      unfold g; split <;> simp [ha,hz]
    refine ⟨g,?_,?_⟩
    · simp only [excess,h1,sum_boole,hT,ht,Nat.cast_id,le_refl]
    · simp only [gain,mean,h2,sum_boole,hT,ht,hq,Nat.cast_pow,Nat.cast_ofNat]
  · obtain ⟨a,ha⟩ := mask_size (show dense b r ≤ b from min_le_left _ _)
    refine ⟨fun _ => a,?_,?_⟩
    · simpa [excess,ha,hq] using (show (2^b : ℕ) * (2^dense b r - 1) ≤ r from dense_fits b r)
    · simp [gain,mean_const,ha]

lemma upper_id (hb : 0 < b) (r : ℕ) :
    1 - fraction (2^b) r = overheadBits b r / (b + overheadBits b r) := by
  have hq : 0 < (2:ℝ)^b := by positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he : (2:ℝ)^b + r/2 = 2^b * (1 + r / (2 * (2:ℝ)^b)) := by field_simp; ring
  have hx : 0 ≤ log (1 + r / (2 * (2:ℝ)^b)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have hx' : 0 < b * log 2 + log (1 + r / (2 * (2:ℝ)^b)) := by positivity
  unfold fraction overheadBits bitsLog
  rw [Nat.cast_pow,Nat.cast_ofNat,he,log_mul hq.ne' (by positivity),log_pow]
  have ratio (x y z : ℝ) (hz : 0 < z) (hs : 0 < x*z+y) :
      1 - x*z/(x*z+y) = (y/z)/(x+y/z) := by
    have ha : 0 < x+y/z := by rw [← mul_div_cancel_right₀ x hz.ne',← add_div]; positivity
    field_simp
  exact ratio _ _ _ h2 hx'

/-- Theorem A (2). Both sides concern the very same supremum of family
limsups of differences of infimal joint rates. -/
theorem theorem_A (hb : 0 < b) (r : ℕ) :
    D b r / (8*b) ≤ Gamma b r ∧ Gamma b r ≤ overheadBits b r / (b + overheadBits b r) := by
  obtain ⟨g,hr,hg⟩ := choose_gate hb r
  rw [← hg,← upper_id hb r]
  exact ⟨gamma_lower g hb hr,csSup_le ⟨_,one_family g hb (by decide : 0 < 1) hr⟩
    (fun _ ha => value_upper (one_lt_pow₀ (by decide) hb.ne') ha)⟩

#print axioms theorem_A
end FDBlock
