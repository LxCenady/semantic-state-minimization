import FutureTestsNets

/-! The ordinary ambient Fréchet derivative of the selected signatures.
Cross multiplication makes its linear kernel describe the entire fiber. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
open Filter Topology
variable {P d : ℕ}

def linearLift : Vec d →ₗ[ℝ] H d where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.cases <;> simp

def linPart (u : Row d) : Vec d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (u.comp linearLift)

def aff (u : Row d) (x : Vec d) := u (lift x)

theorem aff_eq (u : Row d) (x : Vec d) : aff u x = linPart u x + aff u 0 := by
  have h : lift x = linearLift x + lift 0 := by
    funext i
    cases i using Fin.cases <;> simp [lift,linearLift]
  unfold aff
  rw [h,map_add]
  rfl

theorem aff_diff (u : Row d) (x : Vec d) : HasFDerivAt (aff u) (linPart u) x := by
  rw [show aff u = fun z => linPart u z + aff u 0 from funext (aff_eq u)]
  exact (linPart u).hasFDerivAt.add_const _

theorem aff_smooth (u : Row d) : ContDiff ℝ 1 (aff u) := by
  rw [show aff u = fun z => linPart u z + aff u 0 from funext (aff_eq u)]
  exact (linPart u).contDiff.add contDiff_const

theorem aff_sub (u : Row d) (x y : Vec d) :
    linPart u (y-x) = aff u y - aff u x := by
  rw [map_sub,aff_eq u y,aff_eq u x,add_sub_add_right_eq_sub]

namespace Model.Tests
variable {M : Model P d} {p : Fin P} (T : M.Tests p)

def ambient (x : Vec d) : T.I → ℝ :=
  fun i => aff (T.test i).u x / aff (T.test i).v x

theorem at_point (x : M.Point p) : T.ambient x.val = T.sig x := rfl

def jac (x : Vec d) : Vec d →ₗ[ℝ] (T.I → ℝ) :=
  (fderiv ℝ T.ambient x).toLinearMap

def rank (x : Vec d) := Module.finrank ℝ (LinearMap.range (T.jac x))

theorem smooth {x : Vec d} (hx : x ∈ M.X p) : ContDiffAt ℝ 1 T.ambient x := by
  apply contDiffAt_pi.mpr
  intro i
  exact (aff_smooth _).contDiffAt.div (aff_smooth _).contDiffAt
    ((T.test i).positive ⟨x,hx⟩).ne'

theorem strict {x : Vec d} (hx : x ∈ M.X p) :
    HasStrictFDerivAt T.ambient (fderiv ℝ T.ambient x) x :=
  (T.smooth hx).hasStrictFDerivAt le_rfl

/-- Differentiate the numerator identity on a neighborhood where the
denominator stays positive. This avoids using a derivative within a face. -/
theorem jac_row {x : Vec d} (hx : x ∈ M.X p) (i : T.I) (z : Vec d) :
    T.ambient x i * linPart (T.test i).v z + aff (T.test i).v x * T.jac x z i =
      linPart (T.test i).u z := by
  let t := T.test i
  let B : (T.I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have g := B.hasFDerivAt.comp x (T.strict hx).hasFDerivAt
  have h := g.mul (aff_diff t.v x)
  have pos : 0 < aff t.v x := t.positive ⟨x,hx⟩
  have e : aff t.u =ᶠ[𝓝 x] fun y => (B ∘ T.ambient) y * aff t.v y := by
    filter_upwards [(aff_smooth t.v).continuous.continuousAt.eventually
      (lt_mem_nhds pos)] with y hy
    exact (div_mul_cancel₀ (aff t.u y) (ne_of_gt hy)).symm
  have eq := (h.congr_of_eventuallyEq e).unique (aff_diff t.u x)
  exact DFunLike.congr_fun eq z

theorem fiber {x y : Vec d} (hx : x ∈ M.X p) (hy : y ∈ M.X p) :
    T.ambient y = T.ambient x ↔ T.jac x y = T.jac x x := by
  have core (i : T.I) :
      aff (T.test i).v y * (T.ambient y i - T.ambient x i) =
      aff (T.test i).v x * (T.jac x y i - T.jac x x i) := by
    let t := T.test i
    have e := T.jac_row hx i (y-x)
    rw [aff_sub,aff_sub,map_sub,Pi.sub_apply] at e
    have cancel (z : Vec d) (hz : z ∈ M.X p) :
        T.ambient z i * aff t.v z = aff t.u z :=
      div_mul_cancel₀ _ (t.positive ⟨z,hz⟩).ne'
    dsimp only [t] at cancel
    linear_combination -e + cancel y hy - cancel x hx
  rw [funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  have h1 : 0 < aff (T.test i).v x := (T.test i).positive ⟨x,hx⟩
  have h2 : 0 < aff (T.test i).v y := (T.test i).positive ⟨y,hy⟩
  rw [← sub_eq_zero,← mul_eq_zero_iff_left h2.ne',core,
    mul_eq_zero_iff_left h1.ne',sub_eq_zero]

theorem lipschitz (hc : Convex ℝ (M.X p)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ M.X p, ∀ y ∈ M.X p,
      dist (T.ambient x) (T.ambient y) ≤ L * dist x y := by
  let U := {x | ContDiffAt ℝ 1 T.ambient x}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h (by simp)
  have smoothU : ContDiffOn ℝ 1 T.ambient U :=
    fun _ h => ContDiffAt.contDiffWithinAt h
  have c := (smoothU.continuousOn_fderiv_of_isOpen op le_rfl).mono
    (show M.X p ⊆ U from fun _ hx => T.smooth hx)
  obtain ⟨L,b⟩ := (M.compact p).exists_bound_of_continuousOn c
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun _ h => (T.smooth h).differentiableAt le_rfl)
    (fun z hz => (b z hz).trans (le_max_right _ _)) hy hx

end Model.Tests

/-! The rank is maximized over actual phase points, including the boundary.
Nonempty public phases are used for the logarithmic cost. -/
namespace Model
variable {M : Model P d} (T : M.Family)

def ranks : Set ℕ := {r | ∃ p, ∃ x ∈ M.X p, (T p).rank x = r}
def maxRank : ℕ := sSup (ranks T)

theorem ranks_bdd : BddAbove (ranks T) := by
  refine ⟨d,?_⟩
  rintro _ ⟨p,x,_,rfl⟩
  simpa only [Vec,Module.finrank_pi,Fintype.card_fin] using
    ((T p).jac x).finrank_range_le

theorem rank_le (p : Fin P) (x : Vec d) (hx : x ∈ M.X p) :
    (T p).rank x ≤ maxRank T :=
  le_csSup (ranks_bdd T) ⟨p,x,hx,rfl⟩

theorem rank_attained [NeZero P] :
    ∃ p, ∃ x ∈ M.X p, (T p).rank x = maxRank T := by
  obtain ⟨x,hx⟩ := M.inhabited 0
  exact Nat.sSup_mem (s := ranks T) ⟨_,0,x,hx,rfl⟩ (ranks_bdd T)
end Model

/-- A full-dimensional polytope is the convex hull of finitely many points
and has nonempty ambient interior. -/
def FullPoly (S : Set (Vec d)) : Prop :=
  (interior S).Nonempty ∧ ∃ V : Finset (Vec d), S = convexHull ℝ (V : Set (Vec d))

theorem FullPoly.convex {S : Set (Vec d)} (h : FullPoly S) : Convex ℝ S := by
  obtain ⟨V,e⟩ := h.2
  rw [e]
  exact convex_convexHull _ _

end
end SSM.FutureTests
#print axioms SSM.FutureTests.Model.Tests.fiber
#print axioms SSM.FutureTests.Model.Tests.lipschitz
#print axioms SSM.FutureTests.Model.rank_attained