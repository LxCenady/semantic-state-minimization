import TwoScaleGridBlocks

/-! Realize an independent family of actual cycle rewards and a lifted
basis modulo the cycle space. Constants for the latter are chosen only
once per common-past relation. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))


/-- Extract the basis from the generating set itself. In particular a
zero-dimensional cycle space incurs no fixed length cost. -/
theorem fast_blocks :
    ∃ C : ℕ, (h M = 0 → C = 0) ∧ ∀ K m : ℕ, 0 < K →
      Block M (D M.step M.weight) K (C*(K+m)) ((m+1)^h M) := by
  let G : Set (Vec d) := {z | ∃ (p : Q × Q) (s : List A),
    run (pairStep M.step) p s = p ∧ val M p.1 s - val M p.2 s = z}
  obtain ⟨B,sub,span,ind⟩ := exists_linearIndependent ℚ G
  letI : Finite B := ind.finite
  letI : Fintype B := Fintype.ofFinite B
  have card : h M = Fintype.card B := by
    have e : Set.range (Subtype.val : B → Vec d) = B := by ext; simp
    change Module.finrank ℚ (Submodule.span ℚ G) = _
    rw [← span,← finrank_span_eq_card ind,e]
  have fast (i : B) : Fast M i.val := by
    obtain ⟨p,s,cl,eq⟩ := sub i.prop
    rw [← eq]
    exact M.cycle_pack p s cl
  unfold Fast at fast
  choose C spec using fast
  refine ⟨∑ i, C i,?_,?_⟩
  · intro hz
    haveI := Fintype.card_eq_zero_iff.mp (card.symm.trans hz)
    exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  intro K m hk
  choose u len agree step using fun i => spec i K m hk
  rw [card]
  exact independent_block M _ _ ind (fun i => Submodule.subset_span (sub i.prop))
    C u (fun i => ⟨len i,agree i⟩) step

/-- A complement inside V provides directions independent modulo D.
The dimension is exactly the number of slow axes. -/
theorem lift_space (z : Q → Vec d) (j : ℕ) :
    ∃ U : Submodule ℚ (Vec d), U ≤ V M z j ∧ Disjoint (D M.step M.weight) U ∧
      Module.finrank ℚ U = Module.finrank ℚ (V M z j) - h M := by
  let P := D M.step M.weight
  obtain ⟨T,comp⟩ := P.exists_isCompl
  let U := T ⊓ V M z j
  have bot : P ⊓ U = ⊥ := by rw [← inf_assoc,comp.inf_eq_bot,bot_inf_eq]
  have sup : P ⊔ U = V M z j := by
    rw [← sup_inf_assoc_of_le T (show P ≤ V M z j from D_le M z j),
      comp.sup_eq_top,top_inf_eq]
  refine ⟨U,inf_le_right,disjoint_iff.mpr bot,?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq P U
  rw [bot,sup] at eq
  simp at eq
  change _ = _ - Module.finrank ℚ P
  rw [eq,Nat.add_sub_cancel_left]

/-- Clearing denominators scales basis vectors by units over the rationals.
The integer multipliers do not affect injectivity. -/
theorem slow_blocks (j : ℕ) (U : Submodule ℚ (Vec d))
    (slow : ∀ v ∈ U, Slow M j v) :
    ∃ C : ℕ, ∀ l m : ℕ, SamePast M j = SamePast M l →
      Block M U (l+1) (C*((l+1)*m)) ((m+1)^Module.finrank ℚ U) := by
  let B := Module.finBasis ℚ U
  let v := U.subtype ∘ B
  have all (i) : Slow M j (v i) := slow _ (B i).prop
  unfold Slow at all
  choose C t pos spec using all
  let unit := fun i => Units.mk0 (t i : ℚ) (by exact_mod_cast (pos i).ne')
  let dir := fun i => (t i : ℚ) • v i
  have ind : LinearIndependent ℚ dir :=
    (B.linearIndependent.map' U.subtype U.ker_subtype).units_smul unit
  have mem (i) : dir i ∈ U := U.smul_mem _ (B i).prop
  refine ⟨∑ i, C i,?_⟩
  intro l m hrel
  choose x y len agree eq using fun i => spec i l hrel
  choose w pack step using fun i => split_pair M (x i) (y i) (len i) (agree i) m
  have bound i : M.Packed (l+1) (C i * ((l+1)*m)) (w i) := by
    rw [← mul_assoc]
    exact pack i
  have dif i k : val M M.o (w i k).word =
      val M M.o (w i 0).word + (k.val:ℚ) • dir i := by
    rw [step i k,eq i]
  simpa only [Fintype.card_fin] using independent_block M U dir ind mem C w bound dif

end
end SSM.TwoScale

#print axioms SSM.TwoScale.fast_blocks
#print axioms SSM.TwoScale.lift_space
#print axioms SSM.TwoScale.slow_blocks
