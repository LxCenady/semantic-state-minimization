import ExposedBounds

/-! The exposed actions statement, parameterized by the general slow
direction theorem. Scores and gaps use independent normalizations.
Both decision tasks use the very same projection and potential. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.TwoScale SSM.Certificates Separation
variable {Q A J : Type} [Fintype Q] [Fintype A] [Fintype J] [Nonempty J]
    (d : System Q A J) {L : Finset J}

def Law {E : Type} [Fintype E] {Y : Type} (P : (J → ℤ) →+ (E → ℤ))
    (legal : (J → ℤ) → Y → Prop) (z : Q → Vec (Fintype.card E)) :=
  d.Upper P legal z ∧ d.Lower P legal z ∧
    (∀ K, h (d.project P) ≤ r (d.project P) z K) ∧
    ∀ K, Fintype.card Q ≤ K → r (d.project P) z K = r (d.project P) z (Fintype.card Q)

theorem value_law (reps : d.Reps L) (z : Q → Vec (Fintype.card L))
    (slow : ∀ j, ∀ v ∈ V (d.project (takeScores L)) z j, Slow (d.project (takeScores L)) j v) :
    d.Law (takeScores L) Value z := by
  refine ⟨d.projected_upper _ _ _ reps (fun p => d.value_upper reps p),
    d.projected_lower _ _ _ ?_ slow,ranks _ _,r_stable _ _⟩
  exact d.value_transfer reps

theorem decision_law (reps : d.Reps L) (ref : L) (z : Q → Vec (Fintype.card L))
    (slow : ∀ j, ∀ v ∈ V (d.project (takeGaps L ref.val)) z j,
      Slow (d.project (takeGaps L ref.val)) j v) :
    d.Law (takeGaps L ref.val) Wins z ∧ d.Law (takeGaps L ref.val) Winners z := by
  obtain ⟨C,test⟩ := d.decision_transfer reps ref.val ref.property
  refine ⟨⟨d.projected_upper _ _ _ reps (fun p => (d.decision_upper reps (ref:=ref.val) p).1),
    d.projected_lower _ _ _ ?_ slow,ranks _ _,r_stable _ _⟩,
    ⟨d.projected_upper _ _ _ reps (fun p => (d.decision_upper reps (ref:=ref.val) p).2),
    d.projected_lower _ _ _ ?_ slow,ranks _ _,r_stable _ _⟩⟩
  · exact ⟨C,fun I S _ _ n K N x p i b c ok => test I S n K N x p i b c (.inl ok)⟩
  · exact ⟨C,fun I S _ _ n K N x p i b c ok => test I S n K N x p i b c (.inr ok)⟩

def Actions (L : Finset J) :=
  L.Nonempty ∧
  (∃ z : Q → Vec (Fintype.card L), z d.o = 0 ∧
    Normal d.step (pay (d.project (takeScores L))) z ∧ d.Law (takeScores L) Value z) ∧
  ∀ ref : L, ∃ z : Q → Vec (Fintype.card L), z d.o = 0 ∧
    Normal d.step (pay (d.project (takeGaps L ref.val))) z ∧
    d.Law (takeGaps L ref.val) Wins z ∧ d.Law (takeGaps L ref.val) Winners z

theorem actions_of_slow (reps : d.Reps L)
    (slow : ∀ (M : System Q A (Fin (Fintype.card L))) (z : Q → Vec (Fintype.card L)),
      Normal M.step (pay M) z → ∀ j, ∀ v ∈ V M z j, Slow M j v) :
    d.Actions L := by
  obtain ⟨i,hi,_⟩ := d.reps_win reps d.universal
  refine ⟨⟨i,hi⟩,?_,?_⟩
  · let M := d.project (takeScores L)
    obtain ⟨z,anchor,norm⟩ := normalize M.step (SSM.TwoScale.connected M) M.o (pay M)
    exact ⟨z,anchor,norm,d.value_law reps z (slow M z norm)⟩
  · intro ref
    let M := d.project (takeGaps L ref.val)
    obtain ⟨z,anchor,norm⟩ := normalize M.step (SSM.TwoScale.connected M) M.o (pay M)
    exact ⟨z,anchor,norm,d.decision_law reps ref z (slow M z norm)⟩

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.actions_of_slow
