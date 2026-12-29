import FutureTestsCharts

/-! Sup-norm meshes on bounded charts and separated grids. -/
namespace SSM.FutureTests
noncomputable section
open scoped Classical BigOperators
variable {P d r : ℕ} {ε : ℝ}

abbrev Cube (r : ℕ) := {w : Vec r // ∀ i, 0 ≤ w i ∧ w i ≤ 1}

theorem mesh (r : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ key : Cube r → (Fin r → Fin (⌊s⌋₊+1)), ∀ u v,
      key u = key v → dist u.val v.val * s ≤ 1 := by
  let key (u : Cube r) (i : Fin r) : Fin (⌊s⌋₊+1) :=
    ⟨⌊u.val i * s⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_of_le_one_left hs.le
      (u.property i).2))⟩
  refine ⟨key,fun u v eq => ?_⟩
  apply (le_div_iff₀ hs).mp
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have e : ⌊u.val i * s⌋₊ = ⌊v.val i * s⌋₊ := congrArg Fin.val (congrFun eq i)
  have a := Nat.floor_le (mul_nonneg (u.property i).1 hs.le)
  have b := Nat.floor_le (mul_nonneg (v.property i).1 hs.le)
  have c := Nat.lt_floor_add_one (u.val i * s)
  have d := Nat.lt_floor_add_one (v.val i * s)
  rw [e] at a c
  rw [Real.dist_eq,le_div_iff₀ hs,← abs_of_pos hs,← abs_mul,sub_mul,abs_le]
  constructor <;> linarith

namespace Model.Tests
variable {M : Model P d} {p : Fin P} (T : M.Tests p)

theorem upper (h : FullPoly (M.X p)) (hr : ∀ x ∈ M.X p, T.rank x ≤ r) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (covering T.sig ε : ℝ) * ε^r ≤ C := by
  obtain ⟨V,rep⟩ := T.charts h hr
  choose a u hu mem eq using rep
  let w (x : M.Point p) : Cube r := ⟨u x,hu x⟩
  obtain ⟨B,hb,b⟩ := point_lip V r
  obtain ⟨L,hl,l⟩ := T.lipschitz h.convex
  let D := L*B
  have pd : 0 < D := mul_pos (by linarith) (by linarith)
  refine ⟨(Fintype.card (Chart V r) : ℝ) * (D+1)^r,?_⟩
  intro ε he he1
  let s := D/ε
  have ps : 0 < s := div_pos pd he
  obtain ⟨key,good⟩ := mesh r ps
  let tag (x : M.Point p) := (a x,key (w x))
  have near : ∀ x y, tag x = tag y → dist (T.sig x) (T.sig y) ≤ ε := by
    intro x y same
    obtain ⟨ea,ek⟩ := Prod.mk.inj same
    have e : dist (u x) (u y) * (D/ε) ≤ 1 := good _ _ ek
    rw [← mul_div_assoc,div_le_iff₀ he,one_mul,mul_comm] at e
    rw [← eq x,← eq y]
    apply (l _ (mem x) _ (mem y)).trans
    rw [ea]
    apply (mul_le_mul_of_nonneg_left (b _ _ _) (by linarith : 0 ≤ L)).trans
    rw [← mul_assoc]
    exact e
  have bound := (Net.groups _ tag near).bound
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at bound
  have a1 : ((⌊s⌋₊ + 1 : ℕ) : ℝ) * ε ≤ D + 1 := by
    push_cast
    have fl := (le_div_iff₀ he).mp (Nat.floor_le ps.le)
    linarith
  calc
    _ ≤ ((Fintype.card (Chart V r) * (⌊s⌋₊ + 1)^r : ℕ) : ℝ) * ε^r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)
    _ = (Fintype.card (Chart V r) : ℝ) * (((⌊s⌋₊ + 1 : ℕ) : ℝ) * ε)^r := by
      rw [Nat.cast_mul,Nat.cast_pow,mul_pow,mul_assoc]
    _ ≤ _ := by gcongr
end Model.Tests

def grid (h : ℝ) (w : Fin r → Fin (⌊1/h⌋₊+1)) : Vec r := fun i => (w i).val * h

theorem grid_mem {h : ℝ} (hp : 0 < h) (w : Fin r → Fin (⌊1/h⌋₊+1)) :
    ∀ i, 0 ≤ grid h w i ∧ grid h w i ≤ 1 := by
  intro i
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hp.le,?_⟩
  apply (le_div_iff₀ hp).mp
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (w i).isLt)).trans (Nat.floor_le (by positivity))

theorem grid_near {h : ℝ} (hp : 0 < h) {v w : Fin r → Fin (⌊1/h⌋₊+1)}
    (e : dist (grid h v) (grid h w) < h) : v = w := by
  funext i
  have a := (dist_le_pi_dist _ _ i).trans_lt e
  rw [Real.dist_eq,grid,grid,← sub_mul,abs_mul,abs_of_pos hp] at a
  have b := (mul_lt_mul_iff_of_pos_right hp).mp (a.trans_eq (one_mul h).symm)
  rw [abs_lt] at b
  have ab : (v i).val < (w i).val + 1 := by exact_mod_cast
    (by linarith : ((v i).val:ℝ) < (w i).val + 1)
  have ba : (w i).val < (v i).val + 1 := by exact_mod_cast
    (by linarith : ((w i).val:ℝ) < (v i).val + 1)
  exact Fin.ext (by omega)

theorem grid_lower {X Y : Type} [PseudoMetricSpace Y] (f : X → Y)
    (g : Cube r → X) {C : ℝ} (hc : 0 < C)
    (separate : ∀ u v, dist u.val v.val ≤ C * dist (f (g u)) (f (g v)))
    {m : ℕ} (he : 0 < ε) (net : Net f ε m) :
    (1/(3*C))^r ≤ (m:ℝ) * ε^r := by
  obtain ⟨rep,cover⟩ := net
  let h := 3*C*ε
  have hp : 0 < h := by unfold h; positivity
  let y (w : Fin r → Fin (⌊1/h⌋₊+1)) := g ⟨grid h w,grid_mem hp w⟩
  choose label near using fun v => cover (y v)
  have inj : Function.Injective label := by
    intro v w e
    have a := near v
    rw [e] at a
    have b : dist (f (y v)) (f (y w)) ≤ 2*ε := by
      linarith [near w,dist_triangle_right (f (y v)) (f (y w)) (f (rep (label w)))]
    apply grid_near hp
    exact lt_of_le_of_lt (separate ⟨_,grid_mem hp v⟩ ⟨_,grid_mem hp w⟩)
      ((mul_le_mul_of_nonneg_left b hc.le).trans_lt (by unfold h; nlinarith))
  have hi := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hi
  have e : 1/(3*C) ≤ ((⌊1/h⌋₊+1 : ℕ):ℝ) * ε := by
    have a : 1 / (3*C*ε) < ((⌊1/h⌋₊+1 : ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one (1/h)
    apply (div_le_iff₀ he).mp
    rw [div_div]
    exact a.le
  calc
    _ ≤ (((⌊1/h⌋₊+1 : ℕ):ℝ) * ε)^r := by gcongr
    _ = (((⌊1/h⌋₊+1)^r : ℕ):ℝ) * ε^r := by rw [mul_pow,Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

end
end SSM.FutureTests
#print axioms SSM.FutureTests.Model.Tests.upper
#print axioms SSM.FutureTests.grid_lower