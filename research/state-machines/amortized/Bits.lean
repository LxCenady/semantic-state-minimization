import BatchLimit
import Minimal
noncomputable section
open Real Filter Topology FDRelation E84
namespace FDBlock
lemma log_round {n : ℕ} (h : 0 < n) :
    log n / log 2 ≤ bits n ∧ (bits n:ℝ) ≤ log n / log 2 + 1 := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have h1 : (n:ℝ) ≤ 2^bits n := by exact_mod_cast bits_le n
  have h3 : (2:ℝ)^bits n ≤ 2*n := by exact_mod_cast (bits_lt_twice h).le
  have ha := log_le_log hn h1
  have hb := log_le_log (by positivity) h3
  rw [log_pow] at ha
  rw [log_pow,log_mul (by norm_num) hn.ne'] at hb
  rw [div_le_iff₀ h2, ← sub_le_iff_le_add,le_div_iff₀ h2]
  exact ⟨ha,by linarith⟩

theorem bit_limit {X A Y : Type} [Fintype X] [Nonempty X]
    (fix : Bool) (f : X → A → X) (o : X → Y) {q : ℕ} (hq : 0 < q) :
    Tendsto (fun m : ℕ => (bits (states fix f o hq m) : ℝ) / m) atTop
      (𝓝 ((if fix then rate f o q else hRate f o q) / log 2)) := by
  have hl := (batch_limit fix f o hq).div_const (log 2)
  have he : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := hl.add he
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with m
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (log_round (states_pos fix f o hq m)).1 (by positivity)
  · filter_upwards with m
    rw [div_right_comm (log _) (m:ℝ),← add_div]
    exact div_le_div_of_nonneg_right (log_round (states_pos fix f o hq m)).2 (by positivity)

lemma history_power {X A Y S : Type} [Fintype S]
    {f : X → A → X} {o : X → Y} {r : S → Y} {q : ℕ} {C : S → X → Prop}
    (h : Covered f o r q C) (m : ℕ) :
    admissible false f o q m ((Fintype.card S)^m) := by
  classical
  choose row hr using h.2.2
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin m → Fin q) = q^m by simp [Fintype.card_fun])
  refine ⟨Fin m → S,inferInstance,fun s x => ∀ i, C (s i) (x i),read r,⟨?_,?_,?_⟩,
    by simp [Fintype.card_fun],by simp⟩
  · intro x
    choose a ha using fun i => h.1 (x i)
    exact ⟨a,ha⟩
  · exact fun s x hx => funext fun i => h.2.1 _ _ (hx i)
  · intro s a
    refine ⟨fun j i => row (s i) (a i) (e.symm j i),fun x hx => ?_⟩
    choose d hd using (fun i => hr (s i) (a i) (x i) (hx i))
    refine ⟨e d,?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hd

open Letter Letter.Mini in
theorem one_bit_width (n : ℕ) :
    ∃ g : Gate 1, Fintype.card Y = 3 ∧ Fintype.card (S g) = 4 ∧ Fintype.card (Act 1 16) = 34 ∧
    ∀ m : ℕ, E84.bits (states false (move (g := g) (n := n) (l := 16)) obs
        (by decide : 0 < 2) m) ≤ 2*m ∧
      m*(n+2) ≤ E84.bits (states true (move (g := g) (n := n) (l := 16)) obs
        (by decide : 0 < 2) m) := by
  classical
  obtain ⟨g,h1,h2,h3,_,hh,hl⟩ := one_bit n
  refine ⟨g,h1,h2,h3,fun m => ⟨?_,?_⟩⟩
  · apply E84.fits.mpr
    rw [pow_mul,show (2:ℕ)^2 = Fintype.card (S g) from h2.symm]
    exact Nat.find_min' (available _ _ _ (by decide : 0 < 2) _) (history_power hh m)
  · have h := achieves true (move (g := g) (n := n) (l := 16)) obs (by decide : 0 < 2) m
    obtain ⟨T,t,C,ρ,hc,he,hf⟩ := h
    obtain ⟨z,rfl⟩ := hf rfl
    have ha := hl m T z ρ hc
    rw [he] at ha
    have hb := (log_round (states_pos true (move (g := g) (n := n) (l := 16)) obs
      (by decide : 0 < 2) m)).1
    exact_mod_cast ((le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr ha).trans hb
#print axioms bit_limit
#print axioms one_bit_width
end FDBlock
