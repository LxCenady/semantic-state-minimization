import RowsInteraction

/-! Exactly rho coordinates suffice for readout, and exactly rho
independent interaction witnesses can be chosen at bounded lengths. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
open scoped Classical
variable {A I E : Type} [Fintype I] [AddCommGroup E] [Module ℚ E]

theorem separating (U : Submodule ℚ (I → ℚ)) :
    ∃ a : Fin (Module.finrank ℚ U) → I, ∀ x ∈ U, (∀ i, x (a i) = 0) → x = 0 := by
  let F : I → Module.Dual ℚ U := fun i => (LinearMap.proj i).comp U.subtype
  obtain ⟨J,b,_,span,li⟩ := exists_linearIndependent' ℚ F
  letI : Finite J := li.finite
  letI : Fintype J := Fintype.ofFinite J
  have sep (x : U) (hz : ∀ i, x.val (b i) = 0) : x = 0 := by
    have sub : Submodule.span ℚ (Set.range (F ∘ b)) ≤
        LinearMap.ker (Module.Dual.eval ℚ U x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hz i
    rw [span] at sub
    exact Subtype.ext (funext fun i => sub (Submodule.subset_span ⟨i,rfl⟩))
  let G : U →ₗ[ℚ] (J → ℚ) := LinearMap.pi (F ∘ b)
  have inj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x hx => sep x (fun i => congrFun hx i)
  have card : Fintype.card J = Module.finrank ℚ U := by
    apply le_antisymm
    · simpa only [Subspace.dual_finrank_eq] using li.fintype_card_le_finrank
    · simpa using LinearMap.finrank_le_finrank_of_injective inj
  let e := Fintype.equivFinOfCardEq card
  refine ⟨b ∘ e.symm,fun x hx hz => ?_⟩
  have h : (⟨x,hx⟩ : U) = 0 := by
    apply sep
    intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hz (e i)
  exact congrArg Subtype.val h

theorem independent_short [FiniteDimensional ℚ E] (f : List A → E) {K C : ℕ}
    (short : tailSpace f K = Submodule.span ℚ
      {v | ∃ w, K < w.length ∧ w.length ≤ C ∧ eta f w = v}) :
    ∃ w : Fin (rho f K) → List A,
      (∀ i, K < (w i).length ∧ (w i).length ≤ C) ∧
      LinearIndependent ℚ (fun i => eta f (w i)) := by
  let W := {w : List A // K < w.length ∧ w.length ≤ C}
  let v : W → E := fun w => eta f w.val
  have e : tailSpace f K = Submodule.span ℚ (Set.range v) := by
    rw [short]
    congr 1
    ext x
    exact ⟨fun ⟨w,h,g,t⟩ => ⟨⟨w,h,g⟩,t⟩,fun ⟨w,t⟩ => ⟨w.val,w.property.1,w.property.2,t⟩⟩
  obtain ⟨J,b,_,span,li⟩ := exists_linearIndependent' ℚ v
  letI : Finite J := li.finite
  letI : Fintype J := Fintype.ofFinite J
  have card : Fintype.card J = rho f K := by
    rw [rho,e,← span,finrank_span_eq_card li]
  let t := (Fintype.equivFinOfCardEq card).symm
  exact ⟨fun i => (b (t i)).val,fun i => (b (t i)).property,li.comp t t.injective⟩

omit [Module ℚ E] in
theorem two_letters {f : List A → E} (zero : f [] = 0) (single : ∀ a, f [a] = 0)
    {v : List A} (nz : eta f v ≠ 0) : 2 ≤ v.length := by
  cases v with
  | nil => exact False.elim (nz (by simp [eta,delta]))
  | cons a v =>
    cases v with
    | nil => exact False.elim (nz ((eta_singleton f zero a).trans (single a)))
    | cons => simp

end
end SSM.Rows
#print axioms SSM.Rows.separating
#print axioms SSM.Rows.independent_short
