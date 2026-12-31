import Protocol83
import Limit83

/-!
The limiting law for the supremum of gaps of actual finite protocols.
Both strategies solve the same task. The arbitrary choice of a positive
bank count K remains outside the N,b convergence thresholds.
-/

noncomputable section
open Real Filter Topology

namespace E83.Limit

open E83.Protocol

variable {ρ : ℝ}

/-- An explicit error interval on the actual protocol extremum. -/
theorem finite_gap_ratio (hr : 0 < ρ) (hr' : ρ < 1) {N K b : ℕ}
    (hN : 2 ≤ N) (hK : 0 < K) (hb : rate ρ ≤ b) :
    1 - lowerError N K b ρ ≤ (G N K b ρ : ℝ) / target N K b ρ ∧
      (G N K b ρ : ℝ) / target N K b ρ ≤ 1 + upperError N K b ρ :=
  ratio_bounds hr hr' hN hK hb full (upper hr) lower

theorem law_filter {α : Type*} {F : Filter α} {N K b : α → ℕ}
    (hr : 0 < ρ) (hr' : ρ < 1) (hN : Tendsto N F atTop)
    (hb : Tendsto b F atTop) (hK : ∀ᶠ i in F, 0 < K i) :
    Tendsto (fun i => (G (N i) (K i) (b i) ρ : ℝ) / target (N i) (K i) (b i) ρ) F (𝓝 1) :=
  from_finite hr hr' hN hb hK (Eventually.of_forall fun _ => full)
    (Eventually.of_forall fun _ => upper hr) (Eventually.of_forall fun _ => lower)

/-- For any integer sequences, including an oscillating or bounded K. -/
theorem law_sequence (N K b : ℕ → ℕ) (hr : 0 < ρ) (hr' : ρ < 1)
    (hN : Tendsto N atTop atTop) (hb : Tendsto b atTop atTop) (hK : ∀ i, 1 ≤ K i) :
    Tendsto (fun i => (G (N i) (K i) (b i) ρ : ℝ) /
      min ((K i : ℝ) * b i)
        ((K i : ℝ) * logb 2 (1 / ρ) + logb 2 (logb 2 (N i)))) atTop (𝓝 1) := by
  simpa only [target, rate, one_div, extra] using
    law_filter (K := K) hr hr' hN hb (Eventually.of_forall hK)

/-- Uniform form. The threshold depends only on ρ and ε, simultaneously
for all path bounds, reply widths and positive bank counts. -/
theorem uniform_law (hr : 0 < ρ) (hr' : ρ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N b K : ℕ, M ≤ N → M ≤ b → 1 ≤ K →
      |(G N K b ρ : ℝ) / target N K b ρ - 1| < ε := by
  let A := ℕ × ℕ × {k : ℕ // 0 < k}
  let scale := fun i : A => min i.1 i.2.1
  let F := Filter.comap scale atTop
  have base : Tendsto scale F atTop := tendsto_comap
  have hn : Tendsto (fun i : A => i.1) F atTop :=
    tendsto_atTop_mono (fun _ => min_le_left _ _) base
  have hb : Tendsto (fun i : A => i.2.1) F atTop :=
    tendsto_atTop_mono (fun _ => min_le_right _ _) base
  have hk : ∀ᶠ i : A in F, 0 < i.2.2.val := Eventually.of_forall fun i => i.2.2.property
  have ev := Metric.tendsto_nhds.mp (law_filter hr hr' hn hb hk) ε hε
  obtain ⟨M, all⟩ := eventually_atTop.mp (eventually_comap.mp ev)
  refine ⟨M, ?_⟩
  intro N b K hN hB hK
  rw [← Real.dist_eq]
  exact all (min N b) (le_min hN hB) (N, b, ⟨K, hK⟩) rfl

end E83.Limit

#print axioms E83.Limit.finite_gap_ratio
#print axioms E83.Limit.law_filter
#print axioms E83.Limit.law_sequence
#print axioms E83.Limit.uniform_law
