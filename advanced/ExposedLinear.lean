import ExposedTests
import ExposedMixture

/-! Rational reduced-cost feasibility characterizes domination by a
finite menu on all real circulations. A common convex combination works
simultaneously on all circulations. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset
variable {Q A J : Type} (d : System Q A J) (L : Finset J) (i : J)

def Reduced (m : J → ℚ) (v : Q → ℚ) :=
  (∀ j ∈ L, 0 ≤ m j) ∧ (∑ j ∈ L, m j) = 1 ∧
    ∀ e : Q × A, (∑ j ∈ L, m j * (d.gain i j e:ℚ)) + v (d.step e.1 e.2) - v e.1 ≤ 0

theorem Mix.convex (w : d.Mix L i) : ∃ m v, d.Reduced L i m v := by
  let t := (∑ j ∈ L, (w.weights j:ℚ))
  have pos : 0 < t := by unfold t; exact_mod_cast w.positive
  refine ⟨fun j => w.weights j / t,fun p => w.potential p / t,
    fun j _ => by positivity,?_,?_⟩
  · rw [← sum_div]
    exact div_self pos.ne'
  · intro e
    simp only [div_mul_eq_mul_div,← sum_div,← add_div,← sub_div]
    apply div_nonpos_of_nonpos_of_nonneg _ pos.le
    have h := w.reduced e
    unfold combination at h
    exact_mod_cast h

variable [Fintype Q] [Fintype A]

def Dominates := ∀ x, d.Circulation x → ∃ j ∈ L, d.form x i ≤ d.form x j

theorem domination_mix (h : d.Dominates L i) : Nonempty (d.Mix L i) := by
  rcases Elim.integral _ (d.preserved L i) _ (d.derivable L i) with ⟨x,ok⟩|⟨n,pos,cert⟩
  · obtain ⟨w,_,win⟩ := d.win_loop ok
    obtain ⟨j,hj,ge⟩ := h _ (d.visit_flow w)
    rw [visit_form,visit_form] at ge
    exact (not_lt_of_ge (show w.val i ≤ w.val j by exact_mod_cast ge) (win j hj)).elim
  · obtain ⟨m,v,e,good⟩ := cert
    exact ⟨⟨m,v,e.symm ▸ pos,good⟩⟩

theorem potential_zero (v : Q → ℚ) {x : Q × A → ℝ} (flow : d.Circulation x) :
    ∑ e, ((v e.1:ℝ)-v (d.step e.1 e.2)) * x e = 0 := by
  have coordinates (e : Q × A) : (v e.1:ℝ)-v (d.step e.1 e.2) =
      ∑ q, (v q:ℝ) * d.incidence q e := by
    simp [incidence,mark,mul_sub,mul_ite,sum_sub_distrib]
  simp_rw [coordinates,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← mul_sum,flow.2]

theorem reduced_form {m : J → ℚ} {v : Q → ℚ} (h : d.Reduced L i m v)
    {x : Q × A → ℝ} (flow : d.Circulation x) :
    d.form x i ≤ ∑ j ∈ L, (m j:ℝ)*d.form x j := by
  have bound (e : Q × A) :
      (∑ j ∈ L, (m j:ℝ) * (d.gain i j e:ℝ)) ≤ (v e.1:ℝ)-v (d.step e.1 e.2) := by
    have red := h.2.2 e
    exact_mod_cast (show (∑ j ∈ L, m j * (d.gain i j e:ℚ)) ≤ v e.1-v (d.step e.1 e.2)
      by linarith)
  have one : ∑ j ∈ L, (m j:ℝ) = 1 := by exact_mod_cast h.2.1
  have le := (sum_le_sum (s:=univ)
    fun e _ => mul_le_mul_of_nonneg_right (bound e) (flow.1 e)).trans_eq
      (d.potential_zero v flow)
  simp only [sum_mul,mul_assoc] at le
  rw [sum_comm] at le
  simp only [← mul_sum,gain,Int.cast_sub,sub_mul,sum_sub_distrib,mul_sub,← sum_mul,
    one,one_mul] at le
  exact sub_nonpos.mp le

theorem domination_linear :
    d.Dominates L i ↔ ∃ m v, d.Reduced L i m v := by
  constructor
  · intro h
    obtain ⟨w⟩ := d.domination_mix L i h
    exact Mix.convex d L i w
  · rintro ⟨m,v,h⟩ x flow
    have nonempty : L.Nonempty := by
      by_contra bad
      have one := h.2.1
      simp [not_nonempty_iff_eq_empty.mp bad] at one
    obtain ⟨j,hj,best⟩ := exists_max_image L (d.form x) nonempty
    refine ⟨j,hj,(d.reduced_form L i h flow).trans ?_⟩
    have one : ∑ a ∈ L, (m a:ℝ) = 1 := by exact_mod_cast h.2.1
    calc
      _ ≤ ∑ a ∈ L, (m a:ℝ)*d.form x j :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (best a ha)
          (by exact_mod_cast h.1 a ha)
      _ = _ := by rw [← sum_mul,one,one_mul]

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.reduced_form
#print axioms SSM.Exposed.System.domination_linear
