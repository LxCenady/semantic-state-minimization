import AsyncHull

/-! The two-address model of Proposition 10, for arbitrary real decay. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open SSM.Async

structure Rate where
  a : ℝ
  pos : 0 < a
  small : a < 1

abbrev Word := List (Fin 2 × ℝ)
abbrev inputs : Fin 2 → Set ℝ := fun _ => Set.Icc 0 1
abbrev Safe (w : Word) := Legal inputs w
abbrev Machine (S : Type) := Code (Fin 2) S

namespace Rate
variable (r : Rate) {S : Type} {δ : ℝ}

def value : Word → Fin 2 → ℝ
  | [], _ => 0
  | (i,v)::w, j => if j = i then v else r.a * value w j

def region (x y : ℝ) := x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧
  (x ≤ r.a ∨ y ≤ r.a)

theorem unit (w : Word) (hw : Safe w) (i : Fin 2) : r.value w i ∈ Set.Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact ⟨le_rfl,zero_le_one⟩
  | cons a w ih =>
    obtain ⟨j,v⟩ := a
    obtain ⟨hv,hw⟩ := legal_cons.mp hw
    rw [value]
    split
    · exact hv
    · obtain ⟨l,u⟩ := ih hw
      exact ⟨mul_nonneg r.pos.le l,(mul_le_of_le_one_right r.pos.le u).trans r.small.le⟩

theorem reachable (w : Word) (hw : Safe w) : r.region (r.value w 0) (r.value w 1) := by
  refine ⟨r.unit w hw _,r.unit w hw _,?_⟩
  cases w with
  | nil => exact Or.inl r.pos.le
  | cons a w =>
    obtain ⟨j,v⟩ := a
    have u (i : Fin 2) := mul_le_of_le_one_right r.pos.le
      (r.unit w (legal_cons.mp hw).2 i).2
    by_cases e : (0:Fin 2) = j
    · subst j
      exact Or.inr (by simpa [value] using u 1)
    · exact Or.inl (by simpa [value,e] using u 0)

/-- Every point of the two strips is attained with exactly two writes. -/
theorem realize {x y : ℝ} (h : r.region x y) :
    ∃ w : Word, Safe w ∧ w.length = 2 ∧ r.value w 0 = x ∧ r.value w 1 = y := by
  obtain ⟨hx,hy,l|l⟩ := h
  · have scaled : x/r.a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hx.1 r.pos.le,(div_le_iff₀ r.pos).mpr (by simpa)⟩
    refine ⟨[(1,y),(0,x/r.a)],legal_cons.mpr ⟨hy,legal_cons.mpr ⟨scaled,by simp [Legal]⟩⟩,
      rfl,?_,?_⟩ <;> simp [value,mul_div_cancel₀ _ r.pos.ne']
  · have scaled : y/r.a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hy.1 r.pos.le,(div_le_iff₀ r.pos).mpr (by simpa)⟩
    refine ⟨[(0,x),(1,y/r.a)],legal_cons.mpr ⟨hx,legal_cons.mpr ⟨scaled,by simp [Legal]⟩⟩,
      rfl,?_,?_⟩ <;> simp [value,mul_div_cancel₀ _ r.pos.ne']

def Accurate (δ : ℝ) (c : Machine S) :=
  ∀ w, Safe w → ∀ i, |c.read (c.run w) i - r.value w i| ≤ δ/2

/-- The cost counts reachable states, even for a machine presented with
a larger, possibly infinite ambient state space. -/
def Uses (δ : ℝ) (n : ℕ) :=
  ∃ (T : Type) (c : Machine T), r.Accurate δ c ∧ (c.reached inputs).Finite ∧
    Nat.card (c.reached inputs) = n

def online (δ : ℝ) := sInf {n | r.Uses δ n}

theorem online_le (c : Machine S) (ok : r.Accurate δ c) (fin : (c.reached inputs).Finite) :
    r.online δ ≤ Nat.card (c.reached inputs) :=
  Nat.sInf_le (s:={n | r.Uses δ n}) ⟨S,c,ok,fin,rfl⟩

theorem online_le_card [Fintype S] (c : Machine S) (ok : r.Accurate δ c) :
    r.online δ ≤ Fintype.card S := by
  refine (r.online_le c ok (Set.toFinite _)).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- With no requirement of online update, labels may instead be arbitrary
functions of the history. -/
def Snapshot (δ : ℝ) (f : Word → S) (read : S → Fin 2 → ℝ) :=
  ∀ w, Safe w → ∀ i, |read (f w) i - r.value w i| ≤ δ/2

end Rate
end
end SSM.Slice
#print axioms SSM.Slice.Rate.realize
#print axioms SSM.Slice.Rate.reachable
