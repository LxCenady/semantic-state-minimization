import OrderedWorkload
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Sigma

/-! Conditional coding of a refinement of a public, fixed boundary vector. -/
namespace SSM.OrderedRefinement
open SSM.OrderedWorkload

variable {n g : ℕ}

/-- The old answers, padded by the zero and n sentinels. Segment j has
added j new cuts and ends at old (j+1). Empty segments are allowed. -/
structure Plan (n g : ℕ) where
  old : Fin (g+1) → ℕ
  mono : Monotone old
  first : old 0 = 0
  last : old (Fin.last g) = n
  added : Fin g → ℕ

namespace Plan
variable (p : Plan n g)

def lo (j : Fin g) := p.old j.castSucc
def hi (j : Fin g) := p.old j.succ
def width (j : Fin g) := p.hi j - p.lo j

theorem lo_le_hi (j : Fin g) : p.lo j ≤ p.hi j :=
  p.mono (Fin.castSucc_lt_succ j).le

theorem width_eq (j : Fin g) : p.lo j + p.width j = p.hi j :=
  Nat.add_sub_of_le (p.lo_le_hi j)

theorem hi_bound (j : Fin g) : p.hi j ≤ n :=
  (p.mono (Fin.le_last j.succ)).trans p.last.le

theorem separated {j k : Fin g} (h : j < k) : p.hi j ≤ p.lo k :=
  p.mono (Fin.succ_le_castSucc_iff.mpr h)

/-- A single global chain, with one cell for each new or right-hand old cut. -/
structure Cell where
  seg : Fin g
  slot : Fin (p.added seg + 1)

def Cell.tag (x : p.Cell) : Lex (Fin g × ℕ) := toLex (x.seg,x.slot.val)

theorem Cell.tag_inj : Function.Injective (Cell.tag p) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ h
  obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective h)
  change j = k at a
  subst k
  exact congrArg (Cell.mk j) (Fin.ext b)

instance : LinearOrder p.Cell := LinearOrder.lift' _ (Cell.tag_inj p)

instance : Fintype p.Cell :=
  Fintype.ofEquiv (Σ j, Fin (p.added j + 1))
    ⟨fun x => ⟨x.1,x.2⟩,fun x => ⟨x.seg,x.slot⟩,fun _ => rfl,fun _ => rfl⟩

theorem cell_le (a b : p.Cell) :
    a ≤ b ↔ a.seg < b.seg ∨ a.seg = b.seg ∧ a.slot.val ≤ b.slot.val :=
  Prod.Lex.toLex_le_toLex

theorem same_seg (j : Fin g) {a b : Fin (p.added j+1)} (h : a ≤ b) :
    (⟨j,a⟩ : p.Cell) ≤ ⟨j,b⟩ :=
  (p.cell_le _ _).mpr (Or.inr ⟨rfl,h⟩)

theorem before {j k : Fin g} (h : j < k) (a : Fin (p.added j+1)) (b : Fin (p.added k+1)) :
    (⟨j,a⟩ : p.Cell) ≤ ⟨k,b⟩ := (p.cell_le _ _).mpr (Or.inl h)

def anchor (j : Fin g) : p.Cell := ⟨j,Fin.last _⟩
def inserted (j : Fin g) (i : Fin (p.added j)) : p.Cell := ⟨j,i.castSucc⟩

/-- Compatible global boundary vectors. There is no per-segment constraint
in this definition, just global monotonicity and the fixed old projection. -/
@[ext] structure Extension where
  boundary : p.Cell → ℕ
  mono : Monotone boundary
  fixed : ∀ j, boundary (p.anchor j) = p.hi j

theorem upper (x : p.Extension) (j : Fin g) (i : Fin (p.added j+1)) :
    x.boundary ⟨j,i⟩ ≤ p.hi j :=
  (x.mono (p.same_seg j (Fin.le_last i))).trans (x.fixed j).le

theorem lower (x : p.Extension) (j : Fin g) (i : Fin (p.added j+1)) :
    p.lo j ≤ x.boundary ⟨j,i⟩ := by
  cases g with
  | zero => exact Fin.elim0 j
  | succ g =>
    induction j using Fin.cases with
    | zero =>
      have e : p.lo 0 = 0 := p.first
      rw [e]
      exact Nat.zero_le _
    | succ k =>
      have e : p.lo k.succ = p.hi k.castSucc := rfl
      rw [e,← x.fixed]
      exact x.mono (p.before (Fin.castSucc_lt_succ k) _ _)

abbrev Pieces := (j : Fin g) → Chain (p.width j) (p.added j)

def split (x : p.Extension) : p.Pieces := fun j =>
  { atIdx := fun i => x.boundary (p.inserted j i) - p.lo j
    mono := fun _ _ h =>
      Nat.sub_le_sub_right (x.mono (p.same_seg j (Fin.castSucc_le_castSucc_iff.mpr h))) _
    bound := fun i => Nat.sub_le_sub_right (p.upper x j i.castSucc) _ }

def localCuts (c : p.Pieces) (j : Fin g) : Chain (p.width j) (p.added j+1) :=
  (c j).append le_rfl

theorem local_last (c : p.Pieces) (j : Fin g) :
    p.localCuts c j (Fin.last _) = p.width j := by
  simp [localCuts,Chain.append]

theorem local_inserted (c : p.Pieces) (j : Fin g) (i : Fin (p.added j)) :
    p.localCuts c j i.castSucc = c j i := by
  simp [localCuts,Chain.append]

def join (c : p.Pieces) : p.Extension where
  boundary x := p.lo x.seg + p.localCuts c x.seg x.slot
  mono := by
    rintro ⟨j,i⟩ ⟨k,l⟩ h
    rcases (p.cell_le _ _).mp h with h|⟨e,h⟩
    · have le : p.lo j + p.localCuts c j i ≤ p.hi j := by
        rw [← p.width_eq j]
        exact Nat.add_le_add_left ((p.localCuts c j).bound i) _
      exact le.trans ((p.separated h).trans (Nat.le_add_right _ _))
    · change j = k at e
      subst k
      exact Nat.add_le_add_left ((p.localCuts c j).mono h) _
  fixed := by
    intro j
    simp only [anchor,local_last,width_eq]

theorem split_join (c : p.Pieces) : p.split (p.join c) = c := by
  funext j
  apply Chain.ext
  funext i
  simp only [split,join,inserted,local_inserted,Nat.add_sub_cancel_left]

theorem join_split (x : p.Extension) : p.join (p.split x) = x := by
  apply Extension.ext
  funext a
  rcases a with ⟨j,i⟩
  induction i using Fin.lastCases with
  | last => exact ((p.join (p.split x)).fixed j).trans (x.fixed j).symm
  | cast i =>
    change p.lo j + p.localCuts (p.split x) j i.castSucc = _
    rw [local_inserted]
    exact Nat.add_sub_of_le (p.lower x j i.castSucc)

def decomposition : p.Extension ≃ p.Pieces :=
  ⟨p.split,p.join,p.join_split,p.split_join⟩

end Plan
end SSM.OrderedRefinement
#print axioms SSM.OrderedRefinement.Plan.decomposition
