import OrderedRefinement

/-! Dependent mixed-radix rank, most significant segment first. -/
namespace SSM.OrderedRefinement
open SSM.OrderedWorkload

def mixed : {g : ℕ} → (r : Fin g → ℕ) → ((j : Fin g) → Fin (r j)) ≃ Fin (∏ j, r j)
  | 0, r =>
    (Equiv.ofUnique ((j : Fin 0) → Fin (r j)) (Fin 1)).trans
      (finCongr (by simp))
  | g+1, r =>
    (Fin.consEquiv (fun i => Fin (r i))).symm.trans
      (((Equiv.refl _).prodCongr (mixed (fun i : Fin g => r i.succ))).trans
        (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ r).symm)))

theorem mixed_step {g : ℕ} (r : Fin (g+1) → ℕ) (x : (j : Fin (g+1)) → Fin (r j)) :
    (mixed r x).val =
      (x 0).val * (∏ i : Fin g, r i.succ) +
      (mixed (fun i : Fin g => r i.succ) (fun i => x i.succ)).val := by
  conv_rhs => rw [Nat.add_comm,Nat.mul_comm]
  rw [mixed]
  rfl

namespace Plan
variable {n g : ℕ} (p : Plan n g)

def radix (j : Fin g) := (p.width j + p.added j).choose (p.added j)
def states := ∏ j, p.radix j

/-- Exact residual rank conditional on the fixed old answer. -/
def codec : p.Extension ≃ Fin p.states :=
  p.decomposition.trans ((Equiv.piCongrRight
    (fun j => Chain.colex (p.width j) (p.added j))).trans (mixed p.radix))

theorem rank_formula (x : p.Extension) :
    p.codec x = mixed p.radix (fun j => (p.split x j).code) := rfl

theorem decode_formula (r : Fin p.states) :
    p.codec.symm r =
      p.join (fun j => Chain.unrank (p.width j) (p.added j) ((mixed p.radix).symm r j).val) :=
  rfl

end Plan
end SSM.OrderedRefinement
#print axioms SSM.OrderedRefinement.mixed
#print axioms SSM.OrderedRefinement.mixed_step
#print axioms SSM.OrderedRefinement.Plan.codec
