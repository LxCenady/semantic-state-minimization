import FutureTestsRounding

/-! Internal nets, comparison at different radii and minimum label counts.
All constants are independent of the tolerance. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators

variable {X Y : Type} [PseudoMetricSpace Y] {r : ℝ} {m n : ℕ}

def covering (f : X → Y) (r : ℝ) := sInf {m : ℕ | Net f r m}

theorem Net.bound {f : X → Y} (h : Net f r m) : covering f r ≤ m :=
  Nat.sInf_le h

theorem Net.mono [Nonempty X] {f : X → Y} (h : Net f r m) (le : m ≤ n) :
    Net f r n := by
  obtain ⟨rep,cover⟩ := h
  refine ⟨Function.extend (Fin.castLE le) rep (fun _ => Classical.arbitrary _),fun x => ?_⟩
  obtain ⟨i,d⟩ := cover x
  refine ⟨Fin.castLE le i,?_⟩
  rwa [(Fin.castLE_injective le).extend_apply]

theorem Net.indexed {I : Type} [Fintype I] {f : X → Y} (rep : I → X)
    (h : ∀ x, ∃ i, dist (f x) (f (rep i)) ≤ r) : Net f r (Fintype.card I) := by
  let e := Fintype.equivFin I
  refine ⟨rep ∘ e.symm,fun x => ?_⟩
  obtain ⟨i,hi⟩ := h x
  exact ⟨e i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hi⟩

theorem covering_net [TopologicalSpace X] [CompactSpace X] {f : X → Y}
    (hf : Continuous f) (hr : 0 < r) : Net f r (covering f r) := by
  let U (x : X) := f ⁻¹' Metric.ball (f x) r
  have openU (x) : IsOpen (U x) := Metric.isOpen_ball.preimage hf
  have all : Set.univ ⊆ ⋃ x, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hr⟩
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover U openU all
  apply Nat.sInf_mem (s:={m | Net f r m})
  refine ⟨Fintype.card s,Net.indexed (fun i : s => i.val) (fun x => ?_)⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ x))
  obtain ⟨e,mem⟩ := Set.mem_iUnion.mp hy
  exact ⟨⟨y,e⟩,(Metric.mem_ball.mp mem).le⟩

theorem Net.groups [Nonempty X] {I : Type} [Fintype I] (f : X → Y)
    (key : X → I) (small : ∀ x y, key x = key y → dist (f x) (f y) ≤ r) :
    Net f r (Fintype.card I) := by
  let rep (i : I) := if h : ∃ x, key x = i then h.choose else Classical.arbitrary X
  refine Net.indexed rep fun x => ⟨key x,small x _ ?_⟩
  have e : ∃ y, key y = key x := ⟨x,rfl⟩
  unfold rep
  rw [dif_pos e,e.choose_spec]

/-- Subdivide a normalized closed unit ball, then choose one actual point
per occupied piece. Reusing this subdivision works at every positive scale. -/
theorem refine_net {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
     {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, 0 < L ∧ ∀ (X : Type) [Nonempty X] (f : X → E) (r : ℝ), 0 < r →
      ∀ m, Net f r m → Net f (c*r) (L*m) := by
  let s := Metric.closedBall (0:E) 1
  let U := fun y : E => Metric.ball y (c/2)
  have all : s ⊆ ⋃ y, U y := fun x _ => Set.mem_iUnion.mpr
    ⟨x,Metric.mem_ball_self (by positivity)⟩
  obtain ⟨B,cover⟩ := (isCompact_closedBall (0:E) 1).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) all
  refine ⟨Fintype.card B+1,Nat.succ_pos _,?_⟩
  intro X _ f r hr m h
  obtain ⟨rep,cov⟩ := h
  choose label hlabel using cov
  let z (x : X) := r⁻¹ • (f x - f (rep (label x)))
  have mem (x : X) : z x ∈ s := by
    unfold z
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,inv_mul_le_iff₀ hr,mul_one]
    exact hlabel x
  have choose_piece (x : X) : ∃ i : B, dist (z x) i.val < c/2 := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (cover (mem x))
    obtain ⟨e,hit⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y,e⟩,hit⟩
  choose piece near using choose_piece
  let key (x : X) := (piece x,label x)
  have small : ∀ x y, key x = key y → dist (f x) (f y) ≤ c*r := by
    intro x y eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have l := near x
    rw [a] at l
    have u : dist (z x) (z y) ≤ c := by
      linarith [near y,dist_triangle_right (z x) (z y) (piece y).val]
    unfold z at u
    rw [b,dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr,mul_comm] at u
    exact u
  apply (Net.groups f key small).mono
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

namespace Model
variable {P d : ℕ} {M : Model P d} (T : M.Family)

def largest (r : ℝ) : ℕ := Finset.univ.sup fun p => covering (T p).sig r

theorem largest_iff (hr : 0 < r) :
    largest T r ≤ m ↔ ∀ p, Net (T p).sig r m := by
  constructor
  · intro h p
    exact (covering_net (T p).sig_cont hr).mono
      ((Finset.le_sup (f:=fun p => covering (T p).sig r) (Finset.mem_univ p)).trans h)
  · intro h
    exact Finset.sup_le fun p _ => (h p).bound

theorem largest_scale {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, 0 < L ∧ ∀ r : ℝ, 0 < r → largest T (c*r) ≤ L * largest T r := by
  choose K pos refineK using fun p => refine_net (E := (T p).I → ℝ) hc
  let L := Finset.univ.sup K
  refine ⟨L+1,Nat.succ_pos _,fun r hr => (largest_iff T (mul_pos hc hr)).mpr ?_⟩
  intro p
  have le : K p ≤ L := Finset.le_sup (f:=K) (Finset.mem_univ p)
  apply (refineK p _ (T p).sig r hr (largest T r)
    ((largest_iff T hr).mp le_rfl p)).mono
  exact Nat.mul_le_mul_right _ (le.trans (Nat.le_succ _))

variable (A : M.Start)

def feasible (ε : ℝ) (m : ℕ) : Prop := ∃ C : M.Code m, C.Correct A ε

def optimum (ε : ℝ) := sInf {m | feasible A ε m}

theorem achieved (hf : M.Forgets) {ε : ℝ} (he : 0 < ε) :
    IsLeast {m | feasible A ε m} (optimum A ε) := by
  obtain ⟨c,hc,g⟩ := round_all M.select hf
  obtain ⟨C,ok⟩ := g ε he _ ((largest_iff M.select (mul_pos hc he)).mp le_rfl)
  exact ⟨Nat.sInf_mem ⟨_,C,ok A⟩,fun _ h => Nat.sInf_le h⟩

/-- Bounds at a common radius. The same constants work for every dense
initialization and for all positive tolerances, with fixed public phases. -/
theorem precision (hf : M.Forgets) :
    ∃ L U : ℕ, 0 < L ∧ 0 < U ∧ ∀ A : M.Start, DenseStart A → ∀ ε : ℝ, 0 < ε →
      largest T ε ≤ L * optimum A ε ∧ optimum A ε ≤ U * largest T ε := by
  obtain ⟨c,hc,g⟩ := round_all T hf
  obtain ⟨L,hl,small⟩ := largest_scale T (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨U,hu,big⟩ := largest_scale T hc
  refine ⟨L,U,hl,hu,?_⟩
  intro A hd ε he
  have h := achieved A hf he
  constructor
  · obtain ⟨C,ok⟩ := h.1
    have cover : largest T (2*ε) ≤ optimum A ε :=
      (largest_iff T (by positivity)).mpr fun p => C.lower (T p) hd he.le ok
    have a := small (2*ε) (by positivity)
    rw [show (1:ℝ)/2 * (2*ε) = ε by ring] at a
    exact a.trans (Nat.mul_le_mul_left L cover)
  · obtain ⟨C,ok⟩ := g _ he _ ((largest_iff T (mul_pos hc he)).mp (big ε he))
    exact h.2 ⟨C,ok A⟩

/-- A single selection, made independently of forgetting, gives both the
exact future tests and the uniform comparison of online precision costs. -/
theorem finite_future_precision (M : Model P d) :
    ∃ T : M.Family, (∑ p, Fintype.card (T p).I) ≤ P * (d+1).choose 2 ∧
      (∀ p (x y : M.Point p), (T p).sig x = (T p).sig y →
        ∀ t : M.Exp p, t.answer x = t.answer y) ∧
      (M.Forgets → ∃ L U : ℕ, 0 < L ∧ 0 < U ∧
        ∀ A : M.Start, DenseStart A → ∀ ε : ℝ, 0 < ε →
          IsLeast {m | feasible A ε m} (optimum A ε) ∧
          largest T ε ≤ L * optimum A ε ∧ optimum A ε ≤ U * largest T ε) := by
  obtain ⟨S,count,exactness⟩ := finite_tests M
  refine ⟨S,count,exactness,fun h => ?_⟩
  obtain ⟨L,U,hl,hu,b⟩ := precision S h
  exact ⟨L,U,hl,hu,fun A hd ε he => ⟨achieved A h he,b A hd ε he⟩⟩

end Model
end
end SSM.FutureTests
#print axioms SSM.FutureTests.refine_net
#print axioms SSM.FutureTests.Model.achieved
#print axioms SSM.FutureTests.Model.finite_future_precision