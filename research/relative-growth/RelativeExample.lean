import RelativeGrowth

/-! Unshifted hidden spaces agree on every face. Migration in one
direction still needs polynomially many supplementary states. -/
namespace SSM.Relative.Example
noncomputable section
open SSM.Semantic
open scoped Classical BigOperators

def gate (k : ℕ) (x : Counts 2) := if x 1 < k then x 0 else 0

def point (a b : ℕ) : Counts 2 := ![a,b]

theorem size (a b : ℕ) : mass (point a b) = a+b := by
  simp [point,mass,Fin.sum_univ_two]

theorem same (k j : ℕ) (hk : 0 < k) (S : Face 2) :
    hidden (gate k) S ≤ hidden (gate j) S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,onx,ony,h,rfl⟩
  by_cases h1 : (1 : Fin 2) ∈ S
  · let a := point 0 j
    have ona : On S a := by
      intro i hi
      fin_cases i
      · rfl
      · exact (hi h1).elim
    have rel : Future (gate j) (x+a) (y+a) := by
      intro z
      simp only [gate, Pi.add_apply, show a 1 = j by rfl]
      rw [if_neg (by omega),if_neg (by omega)]
    refine Submodule.subset_span ⟨x+a,y+a,fun i hi => ?_,fun i hi => ?_,rel,?_⟩
    · simp [onx i hi,ona i hi]
    · simp [ony i hi,ona i hi]
    · simp only [vec_add,add_sub_add_right_eq_sub]
  · have h0 := h 0
    simp only [add_zero,gate,onx 1 h1,ony 1 h1,if_pos hk] at h0
    have eq : x = y := by
      funext i
      fin_cases i
      · exact h0
      · exact (onx 1 h1).trans (ony 1 h1).symm
    rw [eq,sub_self]
    exact Submodule.zero_mem _

theorem same_hidden (S : Face 2) : hidden (gate 1) S = hidden (gate 2) S :=
  le_antisymm (same 1 2 (by decide) S) (same 2 1 (by decide) S)

theorem zero_unshifted (S : Face 2) : localRank (gate 1) (gate 2) S = 0 := by
  have eq : variation (gate 1) (gate 2) S = ⊥ := by
    apply bot_unique
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    rw [same_hidden] at hw
    exact (observe_zero _ _ _).mpr hw
  simp [localRank,eq]

theorem distinguish (N : ℕ) : N+1 ≤ ambiguity (gate 1) (gate 2) (N+1) := by
  let a := point 0 1
  let val (i : ℕ) := residual (gate 2) (point i 1)
  have inj : Function.Injective val := by
    intro i j eq
    have h := congrFun eq 0
    simpa [val,residual,gate,point] using h
  have mem (i) (hi : i ∈ Finset.range (N+1)) : val i ∈ fibre (gate 1) (gate 2) (N+1) a := by
    have le := Finset.mem_range.mp hi
    refine (mem_fibre _ _ _ _ _).mpr ⟨point i 1,by rw [size];omega,?_,rfl⟩
    intro z
    simp only [gate,Pi.add_apply,show point i 1 1 = 1 by rfl,show a 1 = 1 by rfl]
    rw [if_neg (by omega),if_neg (by omega)]
  have h := (Finset.card_le_card_of_injOn val mem inj.injOn).trans
    (fibre_le (gate 1) (gate 2) (N+1) a)
  rwa [Finset.card_range] at h

theorem budget (N : ℕ) : ambiguity (gate 1) (gate 2) N ≤ 3*(N+1) := by
  refine Finset.sup_le fun a _ => ?_
  let cod := Finset.range 3 ×ˢ Finset.range (N+1)
  let out (p : ℕ × ℕ) := residual (gate 2) (point p.2 p.1)
  have surj : Set.SurjOn out ↑cod ↑(fibre (gate 1) (gate 2) N a) := by
    intro v hv
    obtain ⟨x,hx,_,rfl⟩ := (mem_fibre _ _ _ _ _).mp hv
    simp only [mass,Fin.sum_univ_two] at hx
    refine ⟨(min (x 1) 2,x 0),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp;omega),Finset.mem_range.mpr (by dsimp;omega)⟩,?_⟩
    funext z
    simp only [out,residual,gate,Pi.add_apply,show point (x 0) (min (x 1) 2) 1 =
      min (x 1) 2 by rfl,show point (x 0) (min (x 1) 2) 0 = x 0 by rfl]
    split_ifs <;> omega
  simpa only [cod,Finset.card_product,Finset.card_range] using
    Finset.card_le_card_of_surjOn out surj

theorem relative_one : cost (gate 1) (gate 2) = 1 := by
  have hi := exponent_le (gate 1) (gate 2) 1 3 (fun N => by simpa using budget N)
  by_contra bad
  obtain ⟨K,hK⟩ := (bounded_iff _ _).mp (show cost (gate 1) (gate 2) = 0 by omega)
  have h := ((distinguish K).trans ((exact _ _ _ _).mp (hK (K+1))))
  omega

#print axioms same_hidden
#print axioms zero_unshifted
#print axioms relative_one

end
end SSM.Relative.Example
