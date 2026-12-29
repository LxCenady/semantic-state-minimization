import FutureTestsGrid

/-! Place a small separated r-dimensional cube inside a convex domain.
The chosen point of maximum rank can lie on the boundary. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
open Filter Topology
variable {P d r : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem section_map (A : Vec d →L[ℝ] F)
    (hr : Module.finrank ℝ (LinearMap.range A.toLinearMap) = r) :
    ∃ B : Vec r →L[ℝ] Vec d, ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ≤ K * ‖A (B v)‖ := by
  let V := LinearMap.range A.toLinearMap
  have he : Module.finrank ℝ V = Module.finrank ℝ (Vec r) := by
    simpa only [Vec,Module.finrank_pi,Fintype.card_fin] using hr
  let e := (LinearEquiv.ofFinrankEq V (Vec r) he).toContinuousLinearEquiv
  obtain ⟨g,hg⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    A.toLinearMap.range_rangeRestrict
  let B := LinearMap.toContinuousLinearMap (g.comp e.symm.toLinearEquiv.toLinearMap)
  let K := ‖e.toContinuousLinearMap‖ + 1
  refine ⟨B,K,by unfold K; positivity,fun v => ?_⟩
  have eq : A (B v) = (e.symm v).val := by
    have h := LinearMap.congr_fun hg (e.symm v)
    exact congrArg (fun x : V => x.val) h
  rw [eq]
  have h := e.toContinuousLinearMap.le_of_opNorm_le
    (show ‖e.toContinuousLinearMap‖ ≤ K by unfold K; linarith) (e.symm v)
  change ‖e (e.symm v)‖ ≤ _ at h
  rw [e.apply_symm_apply] at h
  exact h

/-- Strict differentiability compares all nearby pairs. A common fixed
subspace retains a quantitative lower bound even after translation. -/
theorem local_lower {f : Vec d → F} {A : Vec d →L[ℝ] F} {x : Vec d}
    (h : HasStrictFDerivAt f A x)
    (hr : Module.finrank ℝ (LinearMap.range A.toLinearMap) = r) :
    ∃ B : Vec r →L[ℝ] Vec d, ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ y z, dist y x < δ → dist z x < δ → ∀ v, y-z = B v →
        ‖v‖ ≤ K * dist (f y) (f z) := by
  obtain ⟨B,K,hk,lower⟩ := section_map A hr
  let L := ‖B‖ + 1
  have hl : 0 < L := by unfold L; positivity
  let c := 1/(2*K*L)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ,hd,est⟩ := Metric.mem_nhds_iff.mp (h.isLittleO.def hc)
  refine ⟨B,2*K,δ,by positivity,hd,?_⟩
  intro y z hy hz v eq
  have a : ‖f y - f z - A (y - z)‖ ≤ c * ‖y-z‖ :=
    est (show (y,z) ∈ Metric.ball (x,x) δ by
      rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hy hz)
  rw [eq] at a
  have b := B.le_of_opNorm_le (show ‖B‖ ≤ L by unfold L; linarith) v
  have small : K * ‖f y - f z - A (B v)‖ ≤ ‖v‖/2 := by
    calc
      _ ≤ K * (c * (L * ‖v‖)) := by gcongr; exact a.trans (by gcongr)
      _ = _ := by unfold c; field_simp; ring
  have tri : ‖A (B v)‖ ≤ ‖f y - f z‖ + ‖f y - f z - A (B v)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (f y - f z) (f y - f z - A (B v))
  rw [dist_eq_norm]
  linarith [lower v,mul_le_mul_of_nonneg_left tri hk.le]

theorem cube_embed {S : Set (Vec d)} (hc : Convex ℝ S) (hi : (interior S).Nonempty)
    {f : Vec d → F} {A : Vec d →L[ℝ] F} {x : Vec d} (hx : x ∈ S)
    (h : HasStrictFDerivAt f A x)
    (hr : Module.finrank ℝ (LinearMap.range A.toLinearMap) = r) :
    ∃ g : Cube r → S, ∃ C : ℝ, 0 < C ∧
      ∀ u v, dist u.val v.val ≤ C * dist (f (g u).val) (f (g v).val) := by
  obtain ⟨B,K,δ,hk,hd,low⟩ := local_lower h hr
  have cl : x ∈ closure (interior S) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  obtain ⟨z,hz,hzx⟩ := Metric.mem_closure_iff.mp cl (δ/2) (by positivity)
  obtain ⟨η,hη,inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let L := ‖B‖ + 1
  have hl : 0 < L := by unfold L; positivity
  let s := min η (δ/2) / (2*L)
  have hs : 0 < s := by unfold s; positivity
  let y (u : Cube r) := z + B (s • u.val)
  have close (u : Cube r) : dist (y u) z < min η (δ/2) := by
    have norm : ‖u.val‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (u.property i).1]
      exact (u.property i).2
    have e := B.le_of_opNorm_le (show ‖B‖ ≤ L by unfold L; linarith) (s • u.val)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs] at e
    unfold y
    rw [dist_eq_norm,add_sub_cancel_left]
    calc
      _ ≤ L * (s * ‖u.val‖) := e
      _ ≤ L * (s * 1) := by gcongr
      _ = min η (δ/2) / 2 := by unfold s; field_simp; ring
      _ < _ := half_lt_self (by positivity)
  have near (u : Cube r) : dist (y u) x < δ := by
    have a := (lt_min_iff.mp (close u)).2
    linarith [dist_triangle_right (y u) x z]
  let g (u : Cube r) : S := ⟨y u,inside (Metric.mem_ball.mpr (lt_min_iff.mp (close u)).1)⟩
  refine ⟨g,K/s,div_pos hk hs,fun u v => ?_⟩
  have a := low _ _ (near u) (near v) (s • (u.val-v.val))
    (by unfold y; rw [add_sub_add_left_eq_sub,smul_sub,map_sub])
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,← dist_eq_norm] at a
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm]
  exact a

namespace Model
variable {M : Model P d} (T : M.Family)

def Polytopes (M : Model P d) := ∀ p, FullPoly (M.X p)

/-- Two-sided power law at the maximum rank, allowing zero-dimensional
signatures, thin fibers and phase-dependent numbers of reads. -/
theorem power [NeZero P] (h : M.Polytopes) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      a ≤ (largest T ε : ℝ)*ε^(maxRank T) ∧ (largest T ε : ℝ)*ε^(maxRank T) ≤ b := by
  obtain ⟨p,x,hx,hr⟩ := rank_attained T
  obtain ⟨g,C,hc,sep⟩ := cube_embed (h p).convex (h p).1 hx ((T p).strict hx) hr
  choose B bound using fun q => (T q).upper (h q) (rank_le T q)
  obtain ⟨b,hb,le⟩ := finite_bound B
  refine ⟨(1/(3*C))^(maxRank T),b,by positivity,by linarith,?_⟩
  intro ε he h1
  constructor
  · exact grid_lower (T p).sig g hc sep he ((largest_iff T he).mp le_rfl p)
  · obtain ⟨q,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ
      (show (Finset.univ : Finset (Fin P)).Nonempty from ⟨0,Finset.mem_univ _⟩)
      (fun q => covering (T q).sig ε)
    rw [largest,eq]
    exact (bound q ε he h1).trans (le q)

theorem optimal_power [NeZero P] (hf : M.Forgets) (h : M.Polytopes) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ A : M.Start, DenseStart A →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → a ≤ (optimum A ε : ℝ)*ε^(maxRank T) ∧
        (optimum A ε : ℝ)*ε^(maxRank T) ≤ b := by
  obtain ⟨a,b,ha,hb,pow⟩ := power T h
  obtain ⟨L,U,hl,hu,compare⟩ := precision T hf
  refine ⟨a/L,U*b,by positivity,by positivity,?_⟩
  intro A hd ε he h1
  obtain ⟨lo,hi⟩ := compare A hd ε he
  have l : (largest T ε : ℝ) ≤ L*(optimum A ε : ℝ) := by exact_mod_cast lo
  have u : (optimum A ε : ℝ) ≤ U*(largest T ε : ℝ) := by exact_mod_cast hi
  have pos : 0 ≤ ε^maxRank T := by positivity
  constructor
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < L),mul_comm,← mul_assoc]
    exact (pow ε he h1).1.trans (mul_le_mul_of_nonneg_right l pos)
  · apply (mul_le_mul_of_nonneg_right u pos).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow ε he h1).2 (Nat.cast_nonneg _)

end Model
end
end SSM.FutureTests
#print axioms SSM.FutureTests.cube_embed
#print axioms SSM.FutureTests.Model.optimal_power