import Std

/- Two algebraic steps behind the separation lemma. We restrict J to actions
   feasible at both final inputs. The rank and exposure arguments are in prose. -/
namespace Separation
variable {J : Type}

def Wins (f : J → Int) (j : J) : Prop := ∀ i, f i ≤ f j

-- A winner at both endpoints wins at their midpoint. Every action tied
-- at that midpoint also ties at both endpoints.
theorem midpoint {pos neg center : J → Int}
    (aff : ∀ j, pos j + neg j = 2 * center j)
    {j i : J} (p : Wins pos j) (n : Wins neg j) (top : Wins center i) :
    pos i = pos j ∧ neg i = neg j := by
  have a := aff i
  have b := aff j
  have c := p i
  have d := n i
  have e := top j
  omega

-- In particular the outer winner sets are disjoint. The scale of the
-- center need only ensure common feasibility in the choice argument.
theorem disjoint {pos neg center slope : J → Int}
    (left : ∀ i, pos i = center i + slope i)
    (right : ∀ i, neg i = center i - slope i)
    {a b : J} (ha : Wins center a) (hb : Wins center b)
    (diff : slope a ≠ slope b) :
    ∀ j, Wins pos j → ¬Wins neg j := by
  intro j p n
  have aff : ∀ i, pos i + neg i = 2 * center i := by
    intro i
    rw [left,right]
    omega
  have h₁ := midpoint aff p n ha
  have h₂ := midpoint aff p n hb
  have a₁ := left a
  have a₂ := right a
  have b₁ := left b
  have b₂ := right b
  omega

theorem differentValue {pos neg center slope : J → Int}
    (left : ∀ i, pos i = center i + slope i)
    (right : ∀ i, neg i = center i - slope i)
    {a : J} (strict : ∀ j, center j = center a ∧ slope j = slope a ∨
      center j + (slope j).natAbs < center a - (slope a).natAbs)
    (diff : slope a ≠ 0) :
    Wins pos a ∧ Wins neg a ∧ pos a ≠ neg a := by
  have dominate : ∀ j, pos j ≤ pos a ∧ neg j ≤ neg a := by
    intro j
    rw [left,left,right,right]
    have h := strict j
    rcases h with h|h
    · omega
    · omega
  exact ⟨fun j => (dominate j).1, fun j => (dominate j).2, by rw [left,right]; omega⟩

variable {X State : Type}

-- If two prefixes collide, their continuations return a common winner.
-- This statement allows order-dependent updates, and arbitrary tie breaking.
theorem injective_states (state : X → State) (read : State → X → J)
    (score : X → X → J → Int)
    (correct : ∀ x z, Wins (score x z) (read (state x) z))
    (apart : ∀ x y, x ≠ y → ∃ z, ∀ j, Wins (score x z) j → ¬Wins (score y z) j) :
    ∀ x y, state x = state y → x = y := by
  intro x y eq
  by_cases h : x = y
  · exact h
  obtain ⟨z,sep⟩ := apart x y h
  have hx := correct x z
  rw [eq] at hx
  exact False.elim (sep _ hx (correct y z))

theorem center_suffix (w x y : Nat) (big : x + y ≤ w) :
    ∃ z : Nat, (2*x+z : Int) = (w : Int) + ((x : Int) - y) ∧
      (2*y+z : Int) = (w : Int) - ((x : Int) - y) := by
  exact ⟨w-x-y,by omega,by omega⟩

#print axioms midpoint
#print axioms disjoint
#print axioms differentValue
#print axioms injective_states
#print axioms center_suffix
end Separation
