import ExposedActions
import TwoScaleCompute

/-! The feasibility rows and projected edge weights stay within the
input coefficient bound plus one bit. The polynomial running time of
rational linear programming is separate from these size statements. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.Certificates SSM.TwoScale SSM.TwoScale.Compute Finset
variable {Q A J E : Type} {b : ℕ} (d : System Q A J)

def Bounded (b : ℕ) := ∀ p a i, (d.weight p a i).natAbs ≤ 2^b

theorem gain_size (input : d.Bounded b) (i j : J) (e : Q × A) :
    (d.gain i j e).natAbs ≤ 2^(b+1) := by
  rw [gain,pow_succ,mul_two]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (input _ _ _) (input _ _ _))

theorem scores_size (input : d.Bounded b) (L : Finset J) :
    WeightBound (d.project (takeScores L)) (2^(b+1)) := by
  intro p a i
  exact (input p a ((Fintype.equivFin L).symm i).val).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem gaps_size (input : d.Bounded b) (L : Finset J) (ref : L) :
    WeightBound (d.project (takeGaps L ref.val)) (2^(b+1)) :=
  fun p a i => d.gain_size input ((Fintype.equivFin L).symm i).val ref.val (p,a)

variable [Fintype Q] [Fintype A] [Fintype J]

theorem strict_entries (input : d.Bounded b) (i : J) :
    ∀ r ∈ d.strictRows i, r.2 ≤ 1 ∧ ∀ e, (r.1 e).natAbs ≤ 2^(b+1) := by
  have one : 1 ≤ 2^(b+1) := Nat.one_le_pow _ _ (by decide)
  have coeff (q : Q) (e : Q × A) : (d.incidence q e).natAbs ≤ 2^(b+1) := by
    apply le_trans _ one
    simp only [incidence,mark]
    split_ifs <;> decide
  have unit (e u : Q × A) : ((unitRow e).1 u).natAbs ≤ 2^(b+1) := by
    unfold unitRow
    simp only
    split <;> simp [one]
  intro r hr
  simp only [strictRows,rows,mem_union,mem_image,mem_univ,true_and] at hr
  rcases hr with (((⟨e,rfl⟩|⟨q,rfl⟩)|⟨q,rfl⟩)|⟨j,_,rfl⟩)|⟨e,rfl⟩
  · exact ⟨Nat.zero_le _,unit e⟩
  · exact ⟨Nat.zero_le _,coeff q⟩
  · exact ⟨Nat.zero_le _,fun e => by simpa using coeff q e⟩
  · exact ⟨le_rfl,d.gain_size input i j⟩
  · exact ⟨le_rfl,unit e⟩

omit [Fintype J] in
theorem projected_computation [Fintype E] (P : (J → ℤ) →+ (E → ℤ))
    (bound : WeightBound (d.project P) (2^(b+1))) :
    let M := d.project P
    let rows := Fintype.card Q ^ 2 * Fintype.card A
    let cols := Fintype.card Q + Fintype.card E
    let w := 2 + Fintype.card Q ^ 2 + (b+1)
    ∃ R : Routes (graph M),
      (∀ K z, Normal M.step (pay M) z → exponents M R K = (h M,r M z K)) ∧
      ∀ j, Sized rows cols w (fastMatrix M R) ∧ Sized rows cols w (B M j) ∧
        Sized rows cols w (BY M j) := by
  let M := d.project P
  obtain ⟨R⟩ := routes_exist (graph M)
  exact ⟨R,compute M R,fun j => all_sizes M R j (b+1) bound⟩

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.strict_entries
#print axioms SSM.Exposed.System.projected_computation
