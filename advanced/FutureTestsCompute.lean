import FutureTestsComputeJacobian
import FutureTestsBits

/-! The effective part of Theorem 11. The computed output itself gives
the signature in the covering and Jacobian claims. -/
namespace SSM.FutureTests.Compute
open SSM.TwoScale.Compute.Program
open scoped BigOperators
variable {P d : ℕ}

noncomputable section
open scoped Classical
open Graph Model

def rationalData (M : Model P d) : Prop :=
  (∀ p q, Finite (M.Edge p q)) ∧
  (∀ p q (e : M.Edge p q) j i, ∃ r : ℚ, M.matrix e (basis d i) j = (r : ℝ)) ∧
  (∀ p (j : M.Menu p) i, ∃ r : ℚ, M.num p j (basis d i) = (r : ℝ)) ∧
  (∀ p (j : M.Menu p) i, ∃ r : ℚ, M.den p j (basis d i) = (r : ℝ))

/-- This existence statement connects the semantic assumptions to a
finite input. The executable selector takes that input as given. -/
theorem represent (M : Model P d) (h : rationalData M) :
    ∃ G : Graph P d, Nonempty (Realizes G M) := by
  obtain ⟨fin,mat,num,den⟩ := h
  letI (p q : Fin P) : Fintype (M.Edge p q) := Fintype.ofFinite _
  let e := fun p q => (Fintype.equivFin (M.Edge p q)).symm
  let G : Graph P d :=
    { edges := fun p q => Fintype.card (M.Edge p q)
      menus := M.reads
      matrix := fun p q a j i => (mat p q (e p q a) j i).choose
      numerator := fun p j i => (num p j i).choose
      denominator := fun p j i => (den p j i).choose }
  exact ⟨G,⟨⟨fun p q => e p q,fun _ => id,fun p q => (e p q).surjective,
    fun _ => Function.surjective_id,fun p q a j i => (mat p q (e p q a) j i).choose_spec,
    fun p j i => (num p j i).choose_spec,fun p j i => (den p j i).choose_spec⟩⟩⟩

namespace Realizes
variable {G : Graph P d} {M : Model P d} (R : Realizes G M)

def max_output_rank :=
  sSup {k : ℕ | ∃ p, ∃ x ∈ M.X p, R.output_rank p x = k}

theorem max_eq (poly : M.Polytopes) (T : M.Family) :
    R.max_output_rank = maxRank T := by
  apply congrArg sSup
  ext k
  constructor
  · rintro ⟨p,x,hx,rfl⟩
    exact ⟨p,x,hx,(R.rank_eq (T p) (poly p).1 _ hx).symm⟩
  · rintro ⟨p,x,hx,rfl⟩
    exact ⟨p,x,hx,R.rank_eq (T p) (poly p).1 _ hx⟩

theorem theorem_eleven [NeZero P] :
    (∑ p, (G.select p).length) ≤ limit P d ∧
    (∀ p i, (R.output p i).path.len < limit P d) ∧
    (∀ p, R.span (G.select p) = M.field p) ∧
    (∀ p (x y : M.Point p), R.sig p x = R.sig p y → ∀ t : M.Exp p, t.answer x = t.answer y) ∧
    (M.Forgets →
      (∃ L U : ℕ, 0 < L ∧ 0 < U ∧ ∀ A : M.Start, DenseStart A →
        ∀ ε : ℝ, 0 < ε → IsLeast {m | feasible A ε m} (optimum A ε) ∧
          R.nets ε ≤ L * optimum A ε ∧ optimum A ε ≤ U * R.nets ε) ∧
      (M.Polytopes →
        (∃ p, ∃ x ∈ M.X p, R.output_rank p x = R.max_output_rank) ∧
        (∀ p, ∀ x ∈ M.X p, R.output_rank p x ≤ R.max_output_rank) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ A : M.Start, DenseStart A → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          IsLeast {b : ℕ | ∃ m ≤ 2^b, feasible A ε m} (bits A ε) ∧
          |(bits A ε : ℝ) - (R.max_output_rank : ℝ) *
            (Real.log (1/ε) / Real.log 2)| ≤ C)) := by
  obtain ⟨count,len,full,det⟩ := R.effective
  refine ⟨count,len,full,det,fun hf => ⟨R.output_precision hf,fun poly => ?_⟩⟩
  let T := M.select
  rw [R.max_eq poly T]
  obtain ⟨p,x,hx,eq⟩ := rank_attained T
  obtain ⟨C,hc,b⟩ := bit_rate T hf poly
  exact ⟨⟨p,x,hx,(R.rank_eq (T p) (poly p).1 x hx).trans eq⟩,
    fun q y hy => (R.rank_eq (T q) (poly q).1 y hy).le.trans (rank_le T q y hy),
    C,hc,fun A hd ε he le => ⟨bit_minimum hf A he,b A hd ε he le⟩⟩

end Realizes
end
end SSM.FutureTests.Compute

#print axioms SSM.FutureTests.Compute.represent
#print axioms SSM.FutureTests.Compute.Realizes.theorem_eleven
