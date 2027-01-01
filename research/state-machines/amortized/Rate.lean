import Share
noncomputable section
open Real Filter Topology FDRelation
namespace FDBlock

/-- Eliminate the rounded number of uncompressed coordinates. -/
lemma remove_rounding {R K N W Q c : ℝ}
    (hN : R ≤ N) (hc : 1 ≤ c) (hq : 1 < Q) (hw : Q ≤ W)
    (run : ∀ m d : ℕ, 0 < m → c * m * W^m ≤ Q^(m+d) →
      R * (m + (d : ℝ)) ≤ m * K + d * N) :
    R ≤ log Q / log W * K + (1 - log Q / log W) * N := by
  have hq0 : 0 < Q := by linarith
  have hw0 : 0 < W := by linarith
  have hc0 : 0 < c := by linarith
  have hl := log_pos hq
  have hw' := log_pos (hq.trans_le hw)
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have he : Tendsto (fun m : ℕ =>
      ((log c + log Q) / m + log (m : ℝ) / m) * (N-R)) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => (log c + log Q) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (h.add hlog).mul_const (N-R)
  have hx : R * log W - K * log Q - (log W - log Q) * N ≤ 0 := by
    apply ge_of_tendsto he
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    let x := (log c + log m + m * (log W - log Q)) / log Q
    have hx0 : 0 ≤ x := div_nonneg (add_nonneg (add_nonneg (log_nonneg hc) (log_nonneg hm1))
      (mul_nonneg hm0.le (sub_nonneg.mpr (log_le_log hq0 hw)))) hl.le
    have hh := (div_le_iff₀ hl).mp (show x ≤ (⌈x⌉₊ : ℝ) from Nat.le_ceil _)
    have hu : (⌈x⌉₊ : ℝ) * log Q ≤ log c + log m + m * (log W - log Q) + log Q := by
      have ht := (lt_div_iff₀ hl).mp (show (⌈x⌉₊ : ℝ) - 1 < x by linarith [Nat.ceil_lt_add_one hx0])
      linarith
    have hr := run m ⌈x⌉₊ hm (by
      rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul hc0.ne' hm0.ne', log_pow, log_pow, Nat.cast_add]
      linarith)
    rw [← add_div, div_mul_eq_mul_div, le_div_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hN),
      mul_le_mul_of_nonneg_right hr hl.le]
  field_simp
  rw [le_div_iff₀ hw']
  linarith

/-- Natural-log form. The quotient of logarithms is base independent. -/
theorem upper_rate {X S A Y : Type} [Fintype X] [Fintype S] [Fintype A] [Fintype Y]
    [Nonempty X] {q r : ℕ} {f : X → A → X} {o : X → Y} {ρ : S → Y} {C : S → X → Prop}
    (sur : Function.Surjective o) (H : Covered f o ρ q C)
    (hr : Fintype.card S ≤ Fintype.card Y + r) (hq : 1 < q) :
    rate f o q ≤ log q / log ((q : ℝ) + r/2) * log (Fintype.card S) +
      (1 - log q / log ((q : ℝ) + r/2)) * log (Fintype.card X) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨s,_⟩ := H.1 x
  letI : Nonempty S := ⟨s⟩
  let c := overhead (Fintype.card X) (Fintype.card (S × A))
  apply remove_rounding (full f o (by omega)) (le_max_left 1 c)
    (by exact_mod_cast hq) (le_add_of_nonneg_right (by positivity))
  intro m d hm hd
  have he : c * m * ((q : ℝ) + r/2)^m ≤ ↑(q^(m+d)) := by
    rw [Nat.cast_pow]
    apply le_trans _ hd
    gcongr
    exact le_max_right _ _
  obtain ⟨_,hz⟩ := compile sur H hr hq.le hm he
  have hh := finite_rate hm hz
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at hh
  exact hh

#print axioms upper_rate
end FDBlock
