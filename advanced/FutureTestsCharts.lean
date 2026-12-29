import FutureTestsJacobian
import Mathlib.Analysis.Convex.Caratheodory

/-! A projected convex-hull argument replaces the vertex-of-a-fiber proof.
The projection is the actual derivative at the current point. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
variable {d r : ℕ} {V : Finset (Vec d)}

abbrev Chart (V : Finset (Vec d)) (r : ℕ) := V × (Fin r → V)

def chartLin (a : Chart V r) : Vec r →ₗ[ℝ] Vec d where
  toFun w := ∑ i, w i • ((a.2 i).val - a.1.val)
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,Finset.smul_sum]

def point (a : Chart V r) (w : Vec r) := a.1.val + chartLin a w

theorem point_lip (V : Finset (Vec d)) (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a : Chart V r) (w z : Vec r),
      dist (point a w) (point a z) ≤ B * dist w z := by
  obtain ⟨B,hb,h⟩ := finite_bound fun a : Chart V r =>
    ‖LinearMap.toContinuousLinearMap (chartLin a)‖
  refine ⟨B,hb,fun a w z => ?_⟩
  rw [point,point,dist_add_left,dist_eq_norm,dist_eq_norm,← map_sub]
  exact (LinearMap.toContinuousLinearMap (chartLin a)).le_of_opNorm_le (h a) _

theorem encode_chart {I : Type} [Fintype I] (z : I → V) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (sum : ∑ i, w i = 1)
    (i₀ : I) (card : Fintype.card {i : I // i ≠ i₀} ≤ r) :
    ∃ a : Chart V r, ∃ u : Vec r, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      point a u = ∑ i, w i • (z i).val := by
  let J := {i : I // i ≠ i₀}
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin r) by rw [Fintype.card_fin]; exact card)
  let v := fun j : J => z j.val
  let t := fun j : J => w j.val
  let a : Chart V r := (z i₀,Function.extend e v (fun _ => z i₀))
  let u := Function.extend e t (fun _ => 0)
  refine ⟨a,u,?_,?_⟩
  · intro i
    unfold u
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [e.injective.extend_apply]
      exact ⟨(hw _).le,(Finset.single_le_sum (fun k _ => (hw k).le)
        (Finset.mem_univ j.val)).trans_eq sum⟩
    · rw [Function.extend_apply' _ _ _ h]
      exact ⟨le_rfl,zero_le_one⟩
  · let g (i : I) := w i • ((z i).val - (z i₀).val)
    have h : (∑ i, g i) = ∑ j : J, g j.val := by
      symm
      apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
      · intro i hi
        have e : i = i₀ := Classical.byContradiction fun he => hi ⟨⟨i,he⟩,rfl⟩
        simp [g,e]
      · intro j; rfl
    have step : (∑ j : J, g j.val) = chartLin a u := by
      change _ = ∑ i, u i • ((a.2 i).val - a.1.val)
      apply Fintype.sum_of_injective e e.injective
      · intro i hi
        unfold u
        rw [Function.extend_apply' _ _ _ hi,zero_smul]
      · intro j
        simp only [a,u,e.injective.extend_apply,g,t,v]
    rw [point,← step,← h]
    simp only [g,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,one_smul]
    change (z i₀).val + _ = _
    abel

theorem compress {F : Type} [AddCommGroup F] [Module ℝ F]
    (A : Vec d →ₗ[ℝ] F) (bound : Module.finrank ℝ (LinearMap.range A) ≤ r)
    {x : Vec d} (hx : x ∈ convexHull ℝ (V : Set (Vec d))) :
    ∃ a : Chart V r, ∃ w : Vec r, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      point a w ∈ convexHull ℝ (V : Set (Vec d)) ∧ A (point a w) = A x := by
  let B := A.rangeRestrict
  have hm : B x ∈ convexHull ℝ (B '' (V : Set (Vec d))) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨x,hx,rfl⟩
  obtain ⟨I,fin,z,w,hz,ind,pos,sum,eq⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have nz : Nonempty I := by
    apply Classical.byContradiction
    intro hn
    have h : (Finset.univ : Finset I) = ∅ :=
      by ext i; exact False.elim (hn ⟨i⟩)
    rw [h,Finset.sum_empty] at sum
    exact zero_ne_one sum
  obtain ⟨i₀⟩ := nz
  have dim := ((affineIndependent_iff_linearIndependent_vsub ℝ z i₀).mp ind).fintype_card_le_finrank
  have pick (i : I) : ∃ v : V, B v.val = z i := by
    obtain ⟨v,hv,h⟩ := hz (Set.mem_range_self i)
    exact ⟨⟨v,hv⟩,h⟩
  choose v hv using pick
  obtain ⟨a,u,hu,rep⟩ := encode_chart v w pos sum i₀ (dim.trans bound)
  refine ⟨a,u,hu,?_,?_⟩
  · rw [rep]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) sum
      (fun i _ => subset_convexHull ℝ _ (v i).property)
  · have e : B (point a u) = B x := by
      rw [rep,map_sum]
      simpa only [map_smul,hv] using eq
    exact congrArg Subtype.val e

namespace Model.Tests
variable {P : ℕ} {M : Model P d} {p : Fin P} (T : M.Tests p)

/-- A finite set of r-parameter charts covers the entire signature image.
Only parameters realizing points in the original domain are used. -/
theorem charts (h : FullPoly (M.X p)) (hr : ∀ x ∈ M.X p, T.rank x ≤ r) :
    ∃ V : Finset (Vec d), ∀ x : M.Point p, ∃ a : Chart V r, ∃ w : Vec r,
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ point a w ∈ M.X p ∧ T.ambient (point a w) = T.sig x := by
  obtain ⟨V,e⟩ := h.2
  refine ⟨V,fun x => ?_⟩
  have hx := e.subset x.property
  obtain ⟨a,w,hw,mem,eq⟩ := compress (T.jac x.val) (hr _ x.property) hx
  rw [← e] at mem
  exact ⟨a,w,hw,mem,(T.fiber x.property mem).mpr eq⟩

end Model.Tests
end
end SSM.FutureTests
#print axioms SSM.FutureTests.compress
#print axioms SSM.FutureTests.Model.Tests.charts