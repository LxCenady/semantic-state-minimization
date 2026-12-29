import FutureTestsComputePrecision
import FutureTestsJacobian

/-! Equality of Jacobian kernels with the restricted basis on domains
having interior. The evaluation point itself may lie on the boundary. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}

noncomputable section
open scoped Classical
open Model Filter Topology
variable {G : Graph P d} {M : Model P d} {p : Fin P}

/-- A scalar answer vector with any finite index set. -/
def ambient {I : Type} (T : I → M.Exp p) (x : Vec d) (i : I) :=
  aff (T i).u x / aff (T i).v x

def jac {I : Type} [Fintype I] (T : I → M.Exp p) (x : Vec d) :=
  (fderiv ℝ (ambient T) x).toLinearMap

theorem jac_identity {I : Type} [Fintype I] (T : I → M.Exp p)
    (x : M.Point p) (i : I) (z : Vec d) :
    (T i).form (linearLift z) (lift x) =
      (T i).denom x * ((T i).denom x * jac T x.val z i) := by
  have smooth : ContDiffAt ℝ 1 (ambient T) x.val := by
    apply contDiffAt_pi.mpr
    intro k
    exact (aff_smooth _).contDiffAt.div (aff_smooth _).contDiffAt ((T k).positive x).ne'
  let t := T i
  let B : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have g := B.hasFDerivAt.comp x.val (smooth.differentiableAt le_rfl).hasFDerivAt
  have h := g.mul (aff_diff t.v x.val)
  have pos : 0 < aff t.v x.val := t.positive x
  have e : aff t.u =ᶠ[𝓝 x.val] fun y => (B ∘ ambient T) y * aff t.v y := by
    filter_upwards [(aff_smooth t.v).continuous.continuousAt.eventually
      (lt_mem_nhds pos)] with y hy
    exact (div_mul_cancel₀ (aff t.u y) (ne_of_gt hy)).symm
  have row : ambient T x.val i * linPart t.v z + aff t.v x.val * jac T x.val z i =
      linPart t.u z := DFunLike.congr_fun
        ((h.congr_of_eventuallyEq e).unique (aff_diff t.u x.val)) z
  have cancel : ambient T x.val i * aff t.v x.val = aff t.u x.val :=
    div_mul_cancel₀ _ pos.ne'
  change linPart t.u z * aff t.v x.val - linPart t.v z * aff t.u x.val =
    aff t.v x.val * (aff t.v x.val * jac T x.val z i)
  rw [← row,← cancel]
  ring

theorem jac_zero {I : Type} [Fintype I] (T : I → M.Exp p) (x : M.Point p) (z : Vec d) :
    jac T x.val z = 0 ↔ ∀ i, (T i).form (linearLift z) (lift x) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [jac_identity,mul_eq_zero_iff_left ((T i).positive x).ne',
    mul_eq_zero_iff_left ((T i).positive x).ne']
  rfl

/-- A restricted relation between cross products also holds in the
first argument's derivative when fixing the second at x. -/
theorem extend_zero (T : M.Tests p) (inter : (interior (M.X p)).Nonempty)
    (x : M.Point p) (z : Vec d) (h : T.jac x.val z = 0) (t : M.Exp p) :
    t.form (linearLift z) (lift x) = 0 := by
  let good (g : C(M.Pair p,ℝ)) := ∃ u : Row d, u (linearLift z) = 0 ∧
    ∀ y : M.Point p, aff u y.val = g (y,x)
  have all (g) (hg : g ∈ Submodule.span ℝ (Set.range (Model.Exp.cross ∘ T.test))) : good g := by
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i,rfl⟩ := hf
      exact ⟨(T.test i).form.flip (lift x),(jac_zero T.test x z).mp h i,fun _ => rfl⟩
    | zero => exact ⟨0,rfl,fun _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu,eu⟩ := ha
      obtain ⟨v,hv,ev⟩ := hb
      refine ⟨u+v,by simp [hu,hv],fun y => ?_⟩
      exact congrArg₂ (· + ·) (eu y) (ev y)
    | smul c a _ ha =>
      obtain ⟨u,hu,eu⟩ := ha
      exact ⟨c • u,by simp [hu],fun y => congrArg (c • ·) (eu y)⟩
  obtain ⟨u,hu,eq⟩ := all _ (T.in_span t)
  obtain ⟨y,hy⟩ := inter
  let v := t.form.flip (lift x)
  have same : aff v =ᶠ[𝓝 y] aff u := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with a ha
    exact (eq ⟨a,ha⟩).symm
  have lin := ((aff_diff u y).congr_of_eventuallyEq same).unique (aff_diff v y)
  exact (DFunLike.congr_fun lin z).symm.trans hu

namespace Realizes
variable (R : Realizes G M)

theorem same_kernel (T : M.Tests p) (inter : (interior (M.X p)).Nonempty)
    (x : M.Point p) :
    LinearMap.ker (jac (R.output p) x.val) = LinearMap.ker (T.jac x.val) := by
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_ker,jac_zero]
  constructor
  · intro h
    apply (jac_zero T.test x z).mpr
    intro i
    have ht : (T.test i).form ∈ R.span (G.select p) := by
      rw [R.closed]
      exact (T.test i).asForm.prop
    generalize (T.test i).form = f at ht ⊢
    induction ht using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨t,ht,rfl⟩ := hf
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
      exact h j
    | zero => rfl
    | add a b _ _ ha hb => simp [ha,hb]
    | smul c a _ ha => simp [ha]
  · exact fun h i => extend_zero T inter x z h _

def output_rank (p : Fin P) (x : Vec d) :=
  Module.finrank ℝ (LinearMap.range (jac (R.output p) x))

theorem rank_eq (T : M.Tests p) (inter : (interior (M.X p)).Nonempty)
    (x : Vec d) (hx : x ∈ M.X p) :
    R.output_rank p x = T.rank x := by
  have h := (jac (R.output p) x).finrank_range_add_finrank_ker
  rw [show LinearMap.ker (jac (R.output p) x) = LinearMap.ker (T.jac x)
    from R.same_kernel T inter ⟨x,hx⟩] at h
  exact Nat.add_right_cancel (h.trans (T.jac x).finrank_range_add_finrank_ker.symm)

end Realizes
end
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.Realizes.rank_eq
