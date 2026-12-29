import AsyncHull

/-! Injecting all target tuples into the reachable labels of any correct
stationary code, including when the legal alphabet is only the test set. -/
namespace SSM.Async
noncomputable section
open scoped Classical
variable {I S : Type} [Fintype I]

def tests (p : I → Cell) (i : I) : Set ℝ := (p i).alphabet
def full (I : Type) : I → Set ℝ := fun _ => Set.Icc 0 1

namespace Code
variable (m : Code I S) (A : I → Set ℝ) (p : I → Cell)

def score (t : ∀ i, (p i).Target) (s : m.reached A) (i : I) :=
  depth ((p i).target (t i)) (m.lo A p s i) (m.hi A p s i)

theorem maximum_forces (ok : m.Correct A p) (incl : ∀ i, tests p i ⊆ A i)
    (t : ∀ i, (p i).Target) (s : m.reached A)
    (maximum : ∀ z, ∑ i, m.score A p t z i ≤ ∑ i, m.score A p t s i) (i : I) :
    (p i).Region ((m.lo A p s i + m.hi A p s i) / 2) (t i) := by
  obtain ⟨h1,h2⟩ := m.diameter A p ok s i
  apply (p i).forced h1 h2
  intro v hv
  have legal := incl i hv
  let z := m.next A s i v legal
  obtain ⟨hl,hu⟩ := m.selected A p ok s i v legal
  refine (depth_mono hl hu).trans ?_
  change m.score A p t z i ≤ m.score A p t s i
  by_contra! h
  refine (not_lt_of_ge (maximum z)) (Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,h⟩)
  intro j _
  by_cases e : j = i
  · subst j
    exact h.le
  · obtain ⟨l,u⟩ := m.untouched A p ok s i v legal j e
    exact depth_mono l u

theorem lower (ok : m.Correct A p) (incl : ∀ i, tests p i ⊆ A i)
    (fin : (m.reached A).Finite) :
    ∏ i, (p i).count ≤ Nat.card (m.reached A) := by
  letI := fin.fintype
  have pick (t : ∀ i, (p i).Target) : ∃ s : m.reached A, ∀ i,
      (p i).Region ((m.lo A p s i + m.hi A p s i) / 2) (t i) := by
    obtain ⟨s,_,h⟩ := Finset.exists_max_image Finset.univ
      (fun z => ∑ i, m.score A p t z i) ⟨m.start A,Finset.mem_univ _⟩
    exact ⟨s,m.maximum_forces A p ok incl t s fun z => h z (Finset.mem_univ z)⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b e
    funext i
    have h := hf a i
    rw [e] at h
    exact (p i).unique h (hf b i)
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_pi,show (∏ i, Fintype.card (p i).Target) = ∏ i, (p i).count by
    simp only [Cell.card_target]] at h

end Code
end
end SSM.Async

#print axioms SSM.Async.Code.lower
