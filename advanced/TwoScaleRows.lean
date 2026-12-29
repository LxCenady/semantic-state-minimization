import TwoScaleHistogram
import WindowResidue

/-! Choose h additive coordinates and r−h bounded-defect coordinates on
the quotient V / D. The rows are integral. Choice is only over a fixed
machine and a fixed past relation, before the length bound is chosen. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

open SSM.FixedMatrix

abbrev Linear (d : ℕ) := Vec d →ₗ[ℚ] ℚ

theorem coordinates {U W : Submodule ℚ (Vec d)} (le : U ≤ W) :
    ∃ (a : Fin (Module.finrank ℚ U) → Linear d)
      (b : Fin (Module.finrank ℚ W - Module.finrank ℚ U) → Linear d),
      (∀ i, U ≤ LinearMap.ker (b i)) ∧
      ∀ x ∈ W, (∀ i, a i x = 0) → (∀ i, b i x = 0) → x = 0 := by
  let W' := U.submoduleOf W
  have eq : Module.finrank ℚ (W ⧸ W') = Module.finrank ℚ W - Module.finrank ℚ U := by
    have sum := W'.finrank_quotient_add_finrank
    rw [show Module.finrank ℚ W' = Module.finrank ℚ U from
      (Submodule.submoduleOfEquivOfLe le).finrank_eq] at sum
    omega
  let a := (Module.finBasis ℚ U).equivFun
  let b := (Module.finBasisOfFinrankEq ℚ (W ⧸ W') eq).equivFun
  obtain ⟨f,hf⟩ := a.toLinearMap.exists_extend
  obtain ⟨g,hg⟩ := (b.toLinearMap.comp W'.mkQ).exists_extend
  have ker (x : Vec d) (hx : x ∈ W) : g x = 0 ↔ x ∈ U := by
    have e : g x = b (W'.mkQ ⟨x,hx⟩) := LinearMap.congr_fun hg (⟨x,hx⟩ : W)
    rw [e,map_eq_zero_iff _ b.injective,← LinearMap.mem_ker,W'.ker_mkQ]
    rfl
  refine ⟨fun i => (LinearMap.proj i).comp f,fun i => (LinearMap.proj i).comp g,?_,?_⟩
  · intro i x hx
    exact congrFun ((ker x (le hx)).mpr hx) i
  · intro x hx A B
    have h : x ∈ U := (ker x hx).mp (funext B)
    have e : a ⟨x,h⟩ = 0 := (LinearMap.congr_fun hf _).symm.trans (funext A)
    exact congrArg Subtype.val ((map_eq_zero_iff _ a.injective).mp e)

theorem as_form (u : Linear d) : ∃ row : Vec d, form row = u := by
  refine ⟨fun j => u (Pi.single j 1),?_⟩
  apply (Pi.basisFun ℚ (Fin d)).ext
  intro i
  rw [Pi.basisFun_apply,form_basis]

abbrev stream (a : Q → A → ℤ) := score M.step a M.o

def faithful (u : Linear d) (a : Q → A → ℤ) :=
  ∀ x y, stream M a x = stream M a y → u (val M M.o x - val M M.o y) = 0

theorem integer_row [Fintype Q] [Fintype A] (u : Linear d) :
    ∃ a : Q → A → ℤ, faithful M u a ∧
      (D M.step M.weight ≤ LinearMap.ker u → ∃ L, Window.Defect (stream M a) L) := by
  obtain ⟨r,rfl⟩ := as_form u
  obtain ⟨b,hb,v,hv⟩ := clear_denominators d r
  refine ⟨weight M.weight v,?_,?_⟩
  · intro x y h
    have e := congrArg (fun a : ℤ => (a:ℚ)) h
    simp only [stream,scaled M.step M.weight r v b hv] at e
    rw [map_sub,sub_eq_zero]
    exact mul_left_cancel₀ (by exact_mod_cast hb : (b:ℚ) ≠ 0) e
  · intro h
    obtain ⟨L,hL⟩ := (bounded_iff M.step M.weight M.o r v b hb hv).mp
      ((bounded_iff_annihilates M.step M.weight M.o (connected M) r).mpr h)
    exact ⟨L,fun x y => abs_le.mpr (hL x y)⟩

variable [Fintype Q] [Fintype A]
theorem coordinate_data (U : Submodule ℚ (Vec d)) (le : D M.step M.weight ≤ U) :
    ∃ (L : ℕ) (a : Fin (h M) → Q → A → ℤ)
        (b : Fin (Module.finrank ℚ U - h M) → Q → A → ℤ),
      (∀ i p s, |a i p s| ≤ (L:ℤ)) ∧
      (∀ i, Window.Defect (stream M (b i)) L) ∧
      ∀ x y, val M M.o x - val M M.o y ∈ U →
        (∀ i, stream M (a i) x = stream M (a i) y) →
        (∀ i, stream M (b i) x = stream M (b i) y) →
        val M M.o x = val M M.o y := by
  obtain ⟨f,g,hg,sep⟩ := coordinates le
  choose a ha using (fun i => integer_row M (f i))
  choose b hb using (fun i => integer_row M (g i))
  choose l hl using (fun i => (hb i).2 (hg i))
  obtain ⟨C,hC⟩ := Finite.exists_le
    (fun t : Fin (h M) × Q × A => (a t.1 t.2.1 t.2.2).natAbs)
  obtain ⟨E,hE⟩ := Finite.exists_le l
  refine ⟨C+E,a,b,?_,?_,?_⟩
  · intro i p s
    have e : (a i p s).natAbs ≤ C := hC (i,p,s)
    rw [← Int.natCast_natAbs]
    omega
  · intro i x y
    exact le_trans (hl i x y) (by exact_mod_cast (hE i).trans (Nat.le_add_left E C))
  · intro x y hxy eq1 eq2
    exact sub_eq_zero.mp (sep _ hxy (fun i => (ha i).1 x y (eq1 i))
      (fun i => (hb i).1 x y (eq2 i)))


end
end SSM.TwoScale

#print axioms SSM.TwoScale.coordinates
#print axioms SSM.TwoScale.coordinate_data
