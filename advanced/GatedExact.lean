import GatedIntervals
import GatedPacking

/-! Theorem 9. Exact reachable label count under common decay. -/
namespace SSM.Gated.Params
noncomputable section
open scoped Classical
open SSM.Async
variable (p : Params) {d : ℕ}

/-- Clamping makes the transition total on arbitrary real arguments.
On legal writes the selected digit already satisfies the bound. -/
def quantizer (d : ℕ) : Code (Fin d) (p.Memory d) where
  initial := ⟨fun _ => 0,by intro j; simp⟩
  step i v z :=
    ⟨replace p.b z.val i (min (p.roundDigit (p.start (z.val i) v)) p.m),
      z.property.replace_ok i (min_le_right _ _)⟩
  read z i := p.midpoint (z.val i)

theorem invariant (w : List (Fin d × ℝ)) (hw : Legal (fun _ => Set.Icc 0 1) w) (i : Fin d) :
    p.Box (((p.quantizer d).run w).val i) (p.value w i) := by
  induction w with
  | nil =>
    change p.Box 0 0
    simp [Box,p.delta_pos.le]
  | cons a w ih =>
    obtain ⟨j,v⟩ := a
    obtain ⟨hv,hist⟩ := legal_cons.mp hw
    let z := (p.quantizer d).run w
    rw [Code.run,value]
    change p.Box (replace p.b z.val j (min (p.roundDigit (p.start (z.val j) v)) p.m) i) _
    by_cases e : i = j
    · subst j
      rw [replace,if_pos rfl,if_pos rfl,min_eq_left (p.digit_bound (z.property.bound i) hv.2)]
      exact p.selected (ih hist) hv
    · rw [replace,if_neg e,if_neg e]
      exact p.decay (ih hist)

theorem accurate (A : Set ℝ) (legal : A ⊆ Set.Icc 0 1) :
    p.Correct A (p.quantizer d) := by
  intro w hw i
  exact p.read_error (p.invariant w (fun a h => legal (hw a h)) i)

/-- One explicit code for every alphabet containing the equally spaced
grid. The cardinality is that of the sorted-coordinate set itself. -/
theorem optimal (d : ℕ) (strong : (p.m:ℝ)*p.Δ < p.β) :
    p.levels.card = p.m+1 ∧ (p.levels : Set ℝ) ⊆ Set.Icc 0 1 ∧
    (∀ (S : Type) [Fintype S] (encode : List (Fin d × ℝ) → S)
      (read : S → ℕ → Fin d → ℝ),
      (∀ w, Legal (fun _ => (p.levels : Set ℝ)) w →
        ∀ i, |read (encode w) w.length i - p.value w i| ≤ p.ε) →
      Fintype.card (p.Memory d) ≤ Fintype.card S) ∧
    ∀ A : Set ℝ, (p.levels : Set ℝ) ⊆ A → A ⊆ Set.Icc 0 1 →
      p.Correct A (p.quantizer d) ∧
      Nat.card ((p.quantizer d).reached (fun _ => A)) = Fintype.card (p.Memory d) ∧
      ∀ (S : Type) (c : Code (Fin d) S), p.Correct A c → (c.reached (fun _ => A)).Finite →
        Fintype.card (p.Memory d) ≤ Nat.card (c.reached (fun _ => A)) := by
  refine ⟨p.levels_card,p.levels_inside,fun _ _ => p.snapshot_lower strong,?_⟩
  intro A incl legal
  have ok := p.accurate (d:=d) A legal
  refine ⟨ok,le_antisymm ?_ (p.lower strong A incl _ ok (Set.toFinite _)),
    fun _ c => p.lower strong A incl c⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem interval_optimum (d : ℕ) (strong : (p.m:ℝ)*p.Δ < p.β) :
    p.Correct (Set.Icc 0 1) (p.quantizer d) ∧
    Nat.card ((p.quantizer d).reached (fun _ => Set.Icc 0 1)) = Fintype.card (p.Memory d) ∧
    ∀ (S : Type) (c : Code (Fin d) S), p.Correct (Set.Icc 0 1) c →
      (c.reached (fun _ => Set.Icc 0 1)).Finite →
      Fintype.card (p.Memory d) ≤ Nat.card (c.reached (fun _ => Set.Icc 0 1)) :=
  (p.optimal d strong).2.2.2 _ p.levels_inside Set.Subset.rfl

end
end SSM.Gated.Params
#print axioms SSM.Gated.Params.accurate
#print axioms SSM.Gated.Params.optimal
#print axioms SSM.Gated.Params.interval_optimum
