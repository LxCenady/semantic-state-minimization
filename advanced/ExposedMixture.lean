import ExposedEnvelope

/-! Nonnegative integral combinations of the circulation constraints
produce the representative mixture and the reduced-cost potentials together.
Dividing all coefficients by the positive total weight gives a rational
convex combination. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Finset Elim
variable {Q A J : Type} (d : System Q A J) (L : Finset J) (i : J)

def combination (m : J → ℕ) (v : Q → ℤ) (e : Q × A) :=
  (∑ j ∈ L, (m j:ℤ)*d.gain i j e) + v (d.step e.1 e.2) - v e.1

def Derived (r : Row (Q × A)) :=
  ∃ (m : J → ℕ) (v : Q → ℤ), (∑ j ∈ L, m j) = r.2 ∧
    ∀ e, d.combination L i m v e ≤ r.1 e

theorem preserved : Preserved (d.Derived L i) := by
  rintro a b r s ⟨m,v,em,hm⟩ ⟨n,w,en,hn⟩
  let M (j) := a*m j+b*n j
  let V (q) : ℤ := a*v q+b*w q
  refine ⟨M,V,?_,fun e => ?_⟩
  · simp only [M,sum_add_distrib,← mul_sum,em,en,Elim.add]
  · have eq : d.combination L i M V e =
        a*d.combination L i m v e + b*d.combination L i n w e := by
      simp only [combination,M,V,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,
        sum_add_distrib,← mul_sum]
      ring
    rw [eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm e) (Int.ofNat_nonneg _))
      (mul_le_mul_of_nonneg_left (hn e) (Int.ofNat_nonneg _))

structure Mix where
  weights : J → ℕ
  potential : Q → ℤ
  positive : 0 < ∑ j ∈ L, weights j
  reduced : ∀ e, d.combination L i weights potential e ≤ 0

variable [Fintype Q] [Fintype A]

theorem derivable : ∀ r ∈ d.rows i L, d.Derived L i r := by
  intro r h
  simp only [rows,mem_union,mem_image,mem_univ,true_and] at h
  rcases h with ((⟨e,rfl⟩|⟨q,rfl⟩)|⟨q,rfl⟩)|⟨j,hj,rfl⟩
  · refine ⟨fun _ => 0,fun _ => 0,by simp [unitRow],fun u => ?_⟩
    simp [combination,unitRow]
    split <;> norm_num
  · refine ⟨fun _ => 0,fun p => -mark p q,by simp,fun e => ?_⟩
    simp only [combination,incidence,Nat.cast_zero,zero_mul,sum_const_zero]
    linarith
  · refine ⟨fun _ => 0,fun p => mark p q,by simp,fun e => ?_⟩
    simp only [combination,incidence,Pi.neg_apply,Nat.cast_zero,zero_mul,sum_const_zero]
    linarith
  · refine ⟨fun k => if j = k then 1 else 0,fun _ => 0,?_,fun e => ?_⟩
    · simp [hj]
    · simp [combination,ite_mul,hj]

variable [Fintype J] [Nonempty J]

theorem mixture_exists (reps : d.Reps L) : Nonempty (d.Mix L i) := by
  rcases Elim.integral _ (d.preserved L i) _ (d.derivable L i) with ⟨x,h⟩|⟨n,pos,cert⟩
  · obtain ⟨w,_,win⟩ := d.win_loop h
    obtain ⟨j,hj,top⟩ := d.reps_win reps w
    exact (not_lt_of_ge (top i) (win j hj)).elim
  · obtain ⟨m,v,e,good⟩ := cert
    exact ⟨⟨m,v,e.symm ▸ pos,good⟩⟩

def mixtures (reps : d.Reps L) : d.Mix L i := Classical.choice (d.mixture_exists L i reps)

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.mixture_exists
