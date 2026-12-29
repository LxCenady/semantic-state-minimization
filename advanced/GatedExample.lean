import GatedCount
import GatedExact

/-! The 64-address count in the paper, computed by the proved recurrence. -/
namespace SSM.Gated
noncomputable section
open SSM.Async

theorem count64 : Fintype.card (States 64 2 15) = 2190612433 := by
  rw [Bands.count_states 64 15 (b:=2) (by decide) 4 (by decide)]
  decide +kernel

theorem bits64 : (2:ℕ)^31 < Fintype.card (States 64 2 15) ∧
    Fintype.card (States 64 2 15) ≤ (2:ℕ)^32 := by
  rw [count64]
  decide +kernel

theorem optimal64 (p : Params) (hb : p.b = 2) (he : p.ε = 1/32) (hβ : 15/16 < p.β) :
    p.Correct (Set.Icc 0 1) (p.quantizer 64) ∧
    Nat.card ((p.quantizer 64).reached (fun _ => Set.Icc 0 1)) = 2190612433 ∧
    ∀ (S : Type) (c : Code (Fin 64) S), p.Correct (Set.Icc 0 1) c →
      (c.reached (fun _ => Set.Icc 0 1)).Finite →
      2190612433 ≤ Nat.card (c.reached (fun _ => Set.Icc 0 1)) := by
  have hm : p.m = 15 := by norm_num [Params.m,Params.Δ,he]
  have strong : (p.m:ℝ)*p.Δ < p.β := by
    norm_num [hm,Params.Δ,he]
    linarith
  have card : Fintype.card (p.Memory 64) = 2190612433 := by
    change Fintype.card (States 64 p.b p.m) = _
    rw [hb,hm,count64]
  simpa only [card] using p.interval_optimum 64 strong

def partialWrite : Params :=
  ⟨2,19/20,1/32,by decide,by norm_num,by norm_num,by norm_num⟩

theorem partial_count :
    Nat.card ((partialWrite.quantizer 64).reached (fun _ => Set.Icc 0 1)) = 2190612433 :=
  (optimal64 partialWrite rfl rfl (by norm_num [partialWrite])).2.1

end
end SSM.Gated
#print axioms SSM.Gated.count64
#print axioms SSM.Gated.optimal64
#print axioms SSM.Gated.partial_count
