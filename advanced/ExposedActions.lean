import ExposedLinear
import ExposedTasks
import TwoScaleSlow

/-! Proposition 5. Every complete choice of exposed representatives
works. One representative per class always suffices. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.TwoScale
variable {Q A J : Type} [Fintype Q] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
    (d : System Q A J)

theorem exposed_actions {L : Finset J} (rep : d.Reps L) : d.Actions L :=
  d.actions_of_slow rep (fun M z norm => slow M z norm)

theorem proposition5 :
    ∃ L : Finset J, d.Reps L ∧ (∀ i ∈ L, ∀ j ∈ L, d.Equivalent i j → i = j) ∧
      d.Actions L ∧ ∀ i, ∃ m v, d.Reduced L i m v ∧
        ∀ x, d.Circulation x → d.form x i ≤ ∑ j ∈ L, (m j:ℝ)*d.form x j := by
  obtain ⟨L,rep,unique⟩ := d.choose_reps
  refine ⟨L,rep,unique,d.exposed_actions rep,?_⟩
  intro i
  obtain ⟨m,v,h⟩ := (d.domination_linear L i).mp (fun _ hx => d.reps_dominate rep i hx)
  exact ⟨m,v,h,fun _ hx => d.reduced_form L i h hx⟩

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.exposed_actions
#print axioms SSM.Exposed.System.proposition5
