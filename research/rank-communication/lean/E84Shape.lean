import E84Types
import E84Kappa
open Real Finset
noncomputable section
namespace E84

variable {d : ℕ}

/-- A finite offset law. Each index comes with an upper endpoint or
a lower endpoint from the same (possibly coarser) partition. -/
structure Shape (d : ℕ) where
  denom : ℕ
  mass : Fin d → ℕ
  p : Fin d → ℝ
  q : Fin d → ℝ
  den : 0 < denom
  positive : ∀ i, 0 < p i
  norm : ∑ i,p i = 1
  exact_mass : ∀ i, (mass i:ℝ) = denom*p i
  inside : ∀ j, q j ∈ Set.Ioo (0:ℝ) 1
  side : ∀ j,
    (q j ≤ 1/2 ∧ (∑ i, if i ≤ j then p i else 0) ≤ q j) ∨
    (1/2 ≤ q j ∧ (∑ i, if j ≤ i then p i else 0) ≤ 1-q j)

namespace Shape
def A (r : Shape d) := ∑ i,negMulLog (r.p i)
def C (r : Shape d) := ∑ i,H (r.q i)

lemma realized (r : Shape d) {w : ℕ} (h : r.denom ∣ w) :
    ∃ f : Fin w → Fin d, ∀ j, (mult f j:ℝ)=w*r.p j := by
  obtain ⟨m,rfl⟩ := h
  have h1 : ∑ j,r.mass j=r.denom := by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_sum]
    simp only [r.exact_mass,← mul_sum,r.norm,mul_one]
  obtain ⟨f,hf⟩ := histogram_exists (r:=fun j => r.mass j * m)
    (show ∑ j,r.mass j*m=r.denom*m by rw [← sum_mul,h1])
  refine ⟨f,fun j => ?_⟩
  rw [hf,Nat.cast_mul,r.exact_mass,Nat.cast_mul]
  ring

lemma C_pos (r : Shape d) : 0 < r.C := by
  have hd : 0<d := by
    by_contra! e
    have h := r.norm
    have hd0 : d=0 := by omega
    subst d
    simp at h
  haveI := NeZero.mk hd.ne'
  exact sum_pos (fun j _ => H_pos (r.inside j)) univ_nonempty

def charge (r : Shape d) (j l : Fin d) :=
  if r.q j ≤ 1/2 then
    if l ≤ j then -log (r.q j) else -log (1-r.q j)
  else if j ≤ l then -log (1-r.q j) else -log (r.q j)

lemma price_pos (r : Shape d) (j l : Fin d) : 0 ≤ r.charge j l := by
  obtain ⟨ha,hb⟩ := r.inside j
  have h0 := log_nonpos ha.le hb.le
  have h1 := log_nonpos (sub_nonneg.mpr hb.le) (sub_le_self 1 ha.le)
  unfold charge
  split_ifs <;> linarith

lemma weighted_twopoint {p : Fin d → ℝ} (hp : ∑ i,p i=1) (s : Fin d → Prop) [DecidablePred s]
    (a b : ℝ) :
    ∑ i,p i * (if s i then a else b) = b+(∑ i,if s i then p i else 0)*(a-b) := by
  calc
    _ = ∑ i, (p i*b + (if s i then p i else 0)*(a-b)) := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,hp,one_mul]

lemma avg_price (r : Shape d) (j : Fin d) :
    ∑ l, r.p l * r.charge j l ≤ binEntropy (r.q j) := by
  obtain ⟨ha,hb⟩ := r.inside j
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  by_cases ht : r.q j = 1/2
  · simp only [charge,ht,le_refl,if_true,show 1-(1:ℝ)/2=1/2 by norm_num,ite_self,← sum_mul,r.norm]
    linarith
  rcases r.side j with h|h
  · have he : 0 ≤ -log (r.q j) - -log (1-r.q j) := by
      linarith only [log_le_log ha (show r.q j ≤ 1 - r.q j by linarith [h.1])]
    simp only [charge,if_pos h.1]
    rw [weighted_twopoint r.norm (fun i => i ≤ j)]
    linarith only [mul_le_mul_of_nonneg_right h.2 he]
  · have h' := lt_of_le_of_ne h.1 (Ne.symm ht)
    have he : 0 ≤ -log (1-r.q j) - -log (r.q j) := by
      linarith only [log_le_log (sub_pos.mpr hb) (show 1-r.q j ≤ r.q j by linarith)]
    simp only [charge,if_neg (not_le.mpr h')]
    rw [weighted_twopoint r.norm (fun i => j ≤ i)]
    linarith only [mul_le_mul_of_nonneg_right h.2 he]

end Shape
end E84
