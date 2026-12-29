import MapAvoid

/-! Dyadic targets in a quotient cannot cover an arithmetic progression.
The two bad sets can use unrelated shifts, subspaces and target vectors. -/
namespace SSM.MapCore
open SSM.Semantic

theorem no_dyadic_triple {E : Type} [AddCommGroup E] [Module ℚ E]
    (a w u : E) (hw : w ≠ 0) (x d : ℕ) (hd : 0 < d)
    {i j k : ℕ}
    (first : a + (x:ℚ) • w = (2:ℚ)^i • u)
    (mid : a + ((x+d:ℕ):ℚ) • w = (2:ℚ)^j • u)
    (last : a + ((x+2*d:ℕ):ℚ) • w = (2:ℚ)^k • u) : False := by
  have endeq : (2:ℚ)^i • u = (2:ℚ)^k • u := by
    by_cases z : u = 0
    · simp [z]
    have e : ((2:ℚ)^i + 2^k) • u = (2:ℚ)^(j+1) • u := by
      rw [add_smul,pow_succ,mul_comm ((2:ℚ)^j),mul_smul,two_smul,← first,← last,← mid]
      push_cast
      module
    rw [dyadic_eq (smul_left_injective ℚ z e)]
  have eq := add_left_cancel (first.trans (endeq.trans last.symm))
  have t : x = x+2*d := by exact_mod_cast (smul_left_injective ℚ hw eq)
  omega

variable {n : ℕ}

def Hits (U : Submodule ℚ (Space n)) (a u w : Space n) (x : ℕ) : Prop :=
  ∃ t : ℕ, a + (x:ℚ) • w - (2:ℚ)^t • u ∈ U

theorem misses (U : Submodule ℚ (Space n)) (a u w : Space n) (hw : w ∉ U)
    {x d : ℕ} (hd : 0 < d) (h0 : Hits U a u w x)
    (h1 : Hits U a u w (x+d)) (h2 : Hits U a u w (x+2*d)) : False := by
  have nonzero : U.mkQ w ≠ 0 := by
    intro h
    apply hw
    rwa [← Submodule.ker_mkQ U,LinearMap.mem_ker]
  have eq {y : ℕ} (h : Hits U a u w y) :
      ∃ i : ℕ, U.mkQ a + (y:ℚ) • U.mkQ w = (2:ℚ)^i • U.mkQ u := by
    obtain ⟨i,e⟩ := h
    refine ⟨i,?_⟩
    rw [← Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,map_add,map_smul,map_smul,
      sub_eq_zero] at e
    exact e
  obtain ⟨_,e0⟩ := eq h0
  obtain ⟨_,e1⟩ := eq h1
  obtain ⟨_,e2⟩ := eq h2
  exact no_dyadic_triple _ _ _ nonzero x d hd e0 e1 e2

theorem dual_avoid (U V : Submodule ℚ (Space n)) (a b u v w : Space n)
    (hu : w ∉ U) (hv : w ∉ V) :
    ∃ j : ℕ, j < 9 ∧ (¬ ∃ t : ℕ, a + (j:ℚ) • w - (2:ℚ)^t • u ∈ U) ∧
      (¬ ∃ t : ℕ, b + (j:ℚ) • w - (2:ℚ)^t • v ∈ V) := by
  classical
  by_contra bad
  have cover (x : ℕ) (lt : x < 9) (h : ¬ Hits U a u w x) : Hits V b v w x :=
    by_contra fun no => bad ⟨x,lt,h,no⟩
  obtain ⟨x,d,hd,bound,e,f⟩ := nine (fun i => decide (Hits U a u w i))
  have e0 := decide_eq_decide.mp e
  have e1 := decide_eq_decide.mp f
  by_cases h : Hits U a u w x
  · exact misses U a u w hu hd h (e0.mp h) (e1.mp (e0.mp h))
  · exact misses V b v w hv hd (cover _ (by omega) h) (cover _ (by omega) (mt e0.mpr h))
      (cover _ bound (mt e1.mpr (mt e0.mpr h)))

end SSM.MapCore

#print axioms SSM.MapCore.dual_avoid
