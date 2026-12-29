import FutureTestsBasis

/-! Quantitative control on compact phase domains. No ambient interior
or density of initialized points is needed for the upper estimates. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators

/-- Norm equivalence is applied only to the span of the restricted functions.
This also covers an empty family, whose span is zero. -/
theorem eval_bound {X I : Type} [TopologicalSpace X] [CompactSpace X] [Fintype I]
    (b : I → C(X,ℝ)) (ind : LinearIndependent ℝ b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ g ∈ Submodule.span ℝ (Set.range b), ∀ x : X, ∀ δ : ℝ,
      0 ≤ δ → (∀ i, |b i x| ≤ δ) → |g x| ≤ K * ‖g‖ * δ := by
  let V := Submodule.span ℝ (Set.range b)
  letI : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range b)
  let B := Basis.span ind
  let a : I → (V →L[ℝ] ℝ) := fun i => LinearMap.toContinuousLinearMap (B.coord i)
  let K := ∑ i, ‖a i‖
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro g hg x δ hd hb
  let v : V := ⟨g,hg⟩
  have e : ∑ i, (a i v) • b i = g := by
    have h := congrArg V.subtype (B.sum_repr v)
    rw [map_sum] at h
    change _ = V.subtype v
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change B.repr v i • b i = B.repr v i • (B i).val
    rw [Basis.span_apply]
  have bound (i : I) : |a i v| ≤ ‖a i‖ * ‖g‖ := by
    simpa only [Real.norm_eq_abs] using (a i).le_opNorm v
  calc
    |g x| = |∑ i, a i v * b i x| := by
      conv_lhs => rw [← e,ContinuousMap.sum_apply]
      rfl
    _ ≤ ∑ i, |a i v * b i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖a i‖ * ‖g‖ * δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (bound i) (hb i) (abs_nonneg _) (by positivity)
    _ = K * ‖g‖ * δ := by simp only [K,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hd

namespace Model
variable {P d : ℕ} {M : Model P d} {p q : Fin P}

def Exp.diff (t : M.Exp p) : C(M.Pair p,ℝ) :=
  ⟨fun z => t.answer z.1 - t.answer z.2,
   (t.continuous.comp continuous_fst).sub (t.continuous.comp continuous_snd)⟩

def Exp.osc (t : M.Exp p) := ‖t.diff‖

theorem Exp.osc_nonneg (t : M.Exp p) : 0 ≤ t.osc := norm_nonneg _

theorem Exp.le_osc (t : M.Exp p) (x y : M.Point p) :
    |t.answer x - t.answer y| ≤ t.osc := by
  simpa only [Real.norm_eq_abs] using t.diff.norm_coe_le_norm (x,y)

theorem Exp.osc_le_iff (t : M.Exp p) {r : ℝ} (hr : 0 ≤ r) :
    t.osc ≤ r ↔ ∀ x y, |t.answer x - t.answer y| ≤ r := by
  refine ⟨fun h x y => (t.le_osc x y).trans h,?_⟩
  intro h
  apply (ContinuousMap.norm_le _ hr).mpr
  rintro ⟨x,y⟩
  rw [Real.norm_eq_abs]
  exact h x y

theorem Exp.abs_cross (t : M.Exp p) (x y : M.Point p) :
    |t.cross (x,y)| = |t.answer x - t.answer y| * (t.denom x * t.denom y) := by
  rw [cross_eq,abs_mul,abs_of_pos (mul_pos (t.positive x) (t.positive y))]

theorem Exp.cross_norm (t : M.Exp p) {b : ℝ} (hb : ∀ x, t.denom x ≤ b) :
    ‖t.cross‖ ≤ t.osc * (b*b) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg t.osc_nonneg (mul_self_nonneg _))).mpr
  rintro ⟨x,y⟩
  rw [Real.norm_eq_abs,abs_cross]
  exact mul_le_mul (t.le_osc x y)
    (mul_le_mul (hb x) (hb y) (t.positive y).le ((t.positive x).le.trans (hb x)))
    (mul_pos (t.positive x) (t.positive y)).le t.osc_nonneg

/-- The compact denominator bounds and the basis constants are uniform in
the starting phase, path, terminal read and pair of states. -/
theorem oscillation_estimate (T : M.Family) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p (t : M.Exp p) (x y : M.Point p),
      |t.answer x - t.answer y| ≤ C * t.osc * dist ((T p).sig x) ((T p).sig y) := by
  obtain ⟨a,b,ha,hb,den⟩ := M.denominator_bounds
  choose K hK h using fun p => eval_bound _ (T p).ind
  obtain ⟨D,hD,bound⟩ := finite_bound (fun p => K p * (b*b) * (b*b) / (a*a))
  refine ⟨D,hD,?_⟩
  intro p t x y
  let R := dist ((T p).sig x) ((T p).sig y)
  have hr : 0 ≤ R := dist_nonneg
  have hδ : 0 ≤ R * (b*b) := mul_nonneg hr (mul_self_nonneg _)
  have test (i : (T p).I) :
      |((Exp.cross ∘ (T p).test) i) (x,y)| ≤ R * (b*b) := by
    let u := (T p).test i
    have hi : |u.answer x - u.answer y| ≤ R := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist ((T p).sig x) ((T p).sig y) i
    rw [Function.comp_apply,Exp.abs_cross]
    exact mul_le_mul hi (mul_le_mul (den _ u x).2 (den _ u y).2
      (u.positive y).le (by linarith)) (mul_pos (u.positive x) (u.positive y)).le hr
  have lower : |t.answer x - t.answer y| * (a*a) ≤ |t.cross (x,y)| := by
    rw [Exp.abs_cross]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (den _ t x).1 (den _ t y).1 ha.le (t.positive x).le) (abs_nonneg _)
  have upper : ‖t.cross‖ ≤ t.osc * (b*b) := Exp.cross_norm t (fun z => (den _ t z).2)
  have ht := t.osc_nonneg
  have hk := hK p
  apply (mul_le_mul_iff_of_pos_right (mul_pos ha ha)).mp
  calc
    _ ≤ |t.cross (x,y)| := lower
    _ ≤ K p * ‖t.cross‖ * (R * (b*b)) := h p _ ((T p).in_span t) (x,y) _ hδ test
    _ ≤ K p * (t.osc * (b*b)) * (R * (b*b)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper (by linarith)) hδ
    _ = (K p * (b*b) * (b*b) / (a*a)) * t.osc * R * (a*a) := by field_simp; ring
    _ ≤ D * t.osc * R * (a*a) := by gcongr; exact bound p

def now (M : Model P d) (p : Fin P) (i : M.Menu p) : M.Exp p := ⟨p,.nil p,i⟩

theorem all_osc_bounded (M : Model P d) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p (t : M.Exp p), t.osc ≤ A := by
  obtain ⟨A,ha,h⟩ := finite_bound (fun i : Σ p, M.Menu p => (M.now i.1 i.2).osc)
  refine ⟨A,ha,fun p t => (t.osc_le_iff (by linarith)).mpr ?_⟩
  intro x y
  have g := (M.now _ t.read).le_osc (t.path.run x) (t.path.run y)
  rw [Exp.answer_run,Exp.answer_run]
  exact g.trans (h ⟨_,t.read⟩)

/-- With no experiments of a given length the supremum is zero. -/
def amplitude (M : Model P d) (t : ℕ) : ℝ :=
  sSup (insert 0 {z | ∃ p, ∃ u : M.Exp p, u.path.len = t ∧ z = u.osc})

theorem amplitude_le (M : Model P d) (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    M.amplitude t ≤ r ↔ ∀ p (u : M.Exp p), u.path.len = t → u.osc ≤ r := by
  constructor
  · intro h p u e
    obtain ⟨A,hA,ha⟩ := M.all_osc_bounded
    apply le_trans _ h
    refine le_csSup ⟨A,?_⟩ (Or.inr ⟨p,u,e,rfl⟩)
    rintro z (rfl|⟨q,v,_,rfl⟩)
    · linarith
    · exact ha _ _
  · intro h
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro z (rfl|⟨p,u,e,rfl⟩)
    · exact hr
    · exact h p u e

open Filter Topology

def Forgets (M : Model P d) := Tendsto M.amplitude atTop (𝓝 0)

def D (T : M.Family) (p : Fin P) (x y : M.Point p) :=
  dist ((T p).sig x) ((T p).sig y)

theorem contracts (T : M.Family) (hf : M.Forgets) :
    ∃ N : ℕ, 0 < N ∧ ∀ p q (u : M.Path p q), N ≤ u.len → ∀ x y,
      D T q (u.run x) (u.run y) ≤ (1/2) * D T p x y := by
  obtain ⟨C,hc,b⟩ := oscillation_estimate T
  have pos : 0 < C := by linarith
  have a : ∀ᶠ t in atTop, M.amplitude t < 1/2 / C :=
    (show Tendsto M.amplitude atTop (𝓝 0) from hf).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨N,hn⟩ := eventually_atTop.1 a
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  intro p q u hl x y
  have hr : 0 ≤ D T p x y := dist_nonneg
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) hr)).mpr
  intro i
  let v := ((T q).test i).before u
  have hv : N ≤ v.path.len := by
    change N ≤ (u.append _).len
    rw [Path.len_append]
    omega
  have g := (M.amplitude_le _ (by positivity : (0:ℝ) ≤ 1/2 / C)).mp
    (hn _ hv).le p v rfl
  have le : C * v.osc ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ pos).mp g
  have e := (b p v x y).trans (mul_le_mul_of_nonneg_right le hr)
  rw [Real.dist_eq]
  simp only [v,Exp.answer_before] at e
  exact e

theorem choose_rate (N : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1/2 ≤ θ^N := by
  have t : Tendsto (fun x : ℝ => x^N) (𝓝[<] 1) (𝓝 ((1:ℝ)^N)) :=
    (continuousAt_id.pow N).continuousWithinAt
  have e : ∀ᶠ x : ℝ in 𝓝[<] 1, 1/2 < x^N :=
    t.eventually (lt_mem_nhds (by norm_num))
  have m : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨θ,⟨a,b⟩,c⟩ := (m.and e).exists
  exact ⟨θ,a,b,c.le⟩

/-- Uniform forgetting implies an exponential bound in the retained
signature metric. No rate of convergence is assumed. -/
theorem exponential (T : M.Family) (hf : M.Forgets) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
      ∀ p (t : M.Exp p) (x y : M.Point p),
        |t.answer x - t.answer y| ≤ K * θ^t.path.len * D T p x y := by
  obtain ⟨N,hn,con⟩ := contracts T hf
  obtain ⟨θ,ht,lt,half⟩ := choose_rate N
  obtain ⟨A,ha,oa⟩ := M.all_osc_bounded
  obtain ⟨C,hc,oc⟩ := oscillation_estimate T
  let K := 2*C*A
  have pa : 0 < A := by linarith
  have pc : 0 < C := by linarith
  have pk : 0 < K := by unfold K; positivity
  refine ⟨K,θ,pk,ht,lt,?_⟩
  suffices g : ∀ n : ℕ, ∀ p (t : M.Exp p), t.path.len = n → ∀ x y,
      |t.answer x - t.answer y| ≤ K * θ^n * D T p x y from
    fun p t => g _ p t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro p ⟨q,u,i⟩ e x y
    change u.len = n at e
    have dr : 0 ≤ D T p x y := dist_nonneg
    by_cases long : N ≤ u.len
    · obtain ⟨r,v,w,hv,rfl⟩ := u.split N long
      rw [Path.len_append,hv] at e
      let z : M.Exp r := ⟨q,w,i⟩
      have b := ih w.len (by omega) r z rfl (v.run x) (v.run y)
      have c := con p r v hv.ge x y
      have sub : D T r (v.run x) (v.run y) ≤ θ^N * D T p x y :=
        c.trans (mul_le_mul_of_nonneg_right half dr)
      have l := b.trans (mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ K * θ^w.len))
      rw [← e,pow_add]
      change |(z.before v).answer x - (z.before v).answer y| ≤ _
      rw [Exp.answer_before,Exp.answer_before]
      exact l.trans_eq (by ring)
    · let z : M.Exp p := ⟨q,u,i⟩
      have low : 1/2 ≤ θ^n := half.trans (pow_le_pow_of_le_one ht.le lt.le (by omega))
      have l : C * z.osc ≤ K * θ^n := by
        calc
          _ ≤ C * A := mul_le_mul_of_nonneg_left (oa p z) pc.le
          _ = K * (1/2) := by unfold K; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left low pk.le
      exact (oc p z x y).trans (mul_le_mul_of_nonneg_right l dr)

end Model
end
end SSM.FutureTests
#print axioms SSM.FutureTests.Model.oscillation_estimate
#print axioms SSM.FutureTests.Model.contracts
#print axioms SSM.FutureTests.Model.exponential
