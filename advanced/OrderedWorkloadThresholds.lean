import OrderedWorkloadRank
import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! Sorted snapshots and fixed nested initial-segment queries.
No discreteness or density assumption on the value order. -/
namespace SSM.OrderedWorkload

variable {m n : ℕ} {V K : Type}

theorem below_card_iff (s : Finset (Fin n))
    (down : ∀ i j : Fin n, i ≤ j → j ∈ s → i ∈ s) (j : Fin n) :
    j.val < s.card ↔ j ∈ s := by
  constructor
  · intro h
    by_contra hmiss
    have sub : s ⊆ Finset.Iio j := by
      intro i hi
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun he => hmiss (down _ _ he hi))
    have hc := Finset.card_le_card sub
    rw [Fin.card_Iio] at hc
    exact (not_le_of_gt h) hc
  · intro hj
    have sub : Finset.Iic j ⊆ s := fun i hi => down _ _ (Finset.mem_Iic.mp hi) hj
    simpa only [Fin.card_Iic] using Finset.card_le_card sub

theorem prefix_mem (i : Fin n) (t : ℕ) :
    i ∈ (List.finRange n).take t ↔ i.val < t := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,e⟩
    rw [List.getElem_take,List.getElem_finRange] at e
    have h : j = i.val := congrArg Fin.val e
    rw [List.length_take,List.length_finRange] at hj
    omega
  · intro h
    refine ⟨i.val,by simp [h],?_⟩
    rw [List.getElem_take,List.getElem_finRange]
    rfl

namespace Chain

/-- Exchange rows and columns of the staircase. -/
def dual (b : Chain n m) : Chain m n where
  atIdx j := (Finset.univ.filter (fun i => b i ≤ j.val)).card
  mono := by
    intro j k hjk
    apply Finset.card_le_card
    exact fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans (Fin.le_iff_val_le_val.mp hjk)⟩
  bound j := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun i => b i ≤ j.val))

theorem dual_iff (b : Chain n m) (i : Fin m) (j : Fin n) :
    i.val < b.dual j ↔ b i ≤ j.val := by
  unfold dual
  rw [below_card_iff]
  · simp
  · intro a c h hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(b.mono h).trans (Finset.mem_filter.mp hc).2⟩

theorem equal_of_cuts {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    (same : ∀ i : Fin n, i.val < x ↔ i.val < y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (lt_irrefl x ((same ⟨x,h.trans_le hy⟩).mpr h))
  · exact h
  · exact False.elim (lt_irrefl y ((same ⟨y,h.trans_le hx⟩).mp h))

theorem dual_dual (b : Chain n m) : b.dual.dual = b := by
  apply Chain.ext
  funext i
  apply equal_of_cuts (b.dual.dual.bound i) (b.bound i)
  intro j
  rw [dual_iff,← not_lt,dual_iff,not_le]

def transpose (n m : ℕ) : Chain n m ≃ Chain m n where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

end Chain

/-- Public predicate family, ordered by inclusion. -/
structure Tests (V : Type) [LinearOrder V] (m : ℕ) where
  pass : Fin m → V → Bool
  down : ∀ i {x y}, x ≤ y → pass i y = true → pass i x = true
  nested : ∀ {i j}, i ≤ j → ∀ x, pass i x = true → pass j x = true

variable [LinearOrder V]

/-- A false flag means strict comparison. At a tie, strict precedes weak. -/
def cuts (t : Fin m → V) (closed : Fin m → Bool)
    (ordered : Monotone t)
    (ties : ∀ i j, i ≤ j → t i = t j → closed i = true → closed j = true) :
    Tests V m where
  pass i x := decide (x < t i ∨ (x = t i ∧ closed i = true))
  down := by
    intro i x y h hp
    simp only [decide_eq_true_eq] at hp ⊢
    rcases hp with p | ⟨e,c⟩
    · exact Or.inl (h.trans_lt p)
    · rcases h.eq_or_lt with q|q
      · exact Or.inr ⟨q.trans e,c⟩
      · exact Or.inl (q.trans_eq e)
  nested := by
    intro i j h x hp
    simp only [decide_eq_true_eq] at hp ⊢
    rcases hp with p | ⟨e,c⟩
    · exact Or.inl (p.trans_le (ordered h))
    · rcases (ordered h).eq_or_lt with q|q
      · exact Or.inr ⟨e.trans q,ties i j h q c⟩
      · exact Or.inl (e.trans_lt q)

theorem cuts_endpoint (t : Fin m → V) (closed : Fin m → Bool) (ordered : Monotone t)
    (ties : ∀ i j, i ≤ j → t i = t j → closed i = true → closed j = true) (i : Fin m) :
    (cuts t closed ordered ties).pass i (t i) = closed i := by simp [cuts]

abbrev Snapshot (V : Type) [LinearOrder V] (n : ℕ) := {x : Fin n → V // Monotone x}

namespace Tests
variable (q : Tests V m)

def failed (v : V) := Finset.univ.filter (fun i => q.pass i v = false)

def level (v : V) : Fin (m+1) :=
  ⟨(q.failed v).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (q.failed v))⟩

theorem level_mono : Monotone q.level := by
  intro x y h
  change (q.failed x).card ≤ (q.failed y).card
  apply Finset.card_le_card
  intro i hi
  obtain ⟨u,f⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨u,Bool.eq_false_iff.mpr (fun p =>
    Bool.eq_false_iff.mp f (q.down i h p))⟩

theorem pass_iff (i : Fin m) (v : V) : q.pass i v = true ↔ (q.level v).val ≤ i.val := by
  have down : ∀ a b : Fin m, a ≤ b → b ∈ q.failed v → a ∈ q.failed v := by
    intro a b h hb
    obtain ⟨_,f⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_false_iff.mpr (fun p =>
      Bool.eq_false_iff.mp f (q.nested h v p))⟩
  change _ ↔ (q.failed v).card ≤ i.val
  rw [← not_lt,below_card_iff _ down]
  simp [failed]

def levels (x : Snapshot V n) : Chain m n where
  atIdx j := (q.level (x.val j)).val
  mono := fun _ _ h => Fin.le_iff_val_le_val.mp (q.level_mono (x.property h))
  bound j := Nat.le_of_lt_succ (q.level (x.val j)).isLt

/-- Every semantic band has a representative. No side information is given to the reader. -/
def Full : Prop := Function.Surjective q.level

theorem levels_onto (full : q.Full) : Function.Surjective (q.levels (n:=n)) := by
  intro b
  choose rep eq using (show ∀ i, ∃ v, q.level v = i from full)
  let f : Fin n → Fin (m+1) := fun j => ⟨b j,Nat.lt_succ_of_le (b.bound j)⟩
  have hm : Monotone (rep ∘ f) := by
    intro i j h
    have hf : f i ≤ f j := Fin.le_iff_val_le_val.mpr (b.mono h)
    rcases hf.eq_or_lt with e|l
    · simp [e]
    · exact le_of_not_gt (fun g => (not_le_of_gt l) (by
        simpa only [eq,Function.comp_apply] using q.level_mono (le_of_lt g)))
  refine ⟨⟨_,hm⟩,Chain.ext ?_⟩
  funext j
  exact congrArg Fin.val (eq (f j))

def boundaries (x : Snapshot V n) : Chain n m := (q.levels x).dual

theorem boundaries_onto (full : q.Full) :
    Function.Surjective (q.boundaries (n:=n)) :=
  (Chain.transpose m n).surjective.comp (q.levels_onto full)

theorem prefix_iff (x : Snapshot V n) (i : Fin m) (j : Fin n) :
    j.val < q.boundaries x i ↔ q.pass i (x.val j) = true :=
  ((q.levels x).dual_iff j i).trans (q.pass_iff i (x.val j)).symm

variable (key : Fin n → K)

/-- Execute the original comparison at every row and project the passing keys in order. -/
def answer (x : Snapshot V n) (i : Fin m) : List K :=
  ((List.finRange n).filter (fun j => q.pass i (x.val j))).map key

def output (key : Fin n → K) (b : Chain n m) (i : Fin m) : List K :=
  ((List.finRange n).take (b i)).map key

theorem answer_output (x : Snapshot V n) (i : Fin m) :
    q.answer key x i = output key (q.boundaries x) i := by
  unfold answer output
  rw [List.Nodup.take_eq_filter_mem (List.nodup_finRange n)]
  congr 1
  apply List.filter_congr
  intro j _
  rw [Bool.eq_iff_iff,List.elem_eq_mem,decide_eq_true_eq,prefix_mem,prefix_iff]

theorem answer_length (x : Snapshot V n) (i : Fin m) :
    (q.answer key x i).length = q.boundaries x i := by
  rw [answer_output,output,List.length_map,List.length_take,List.length_finRange,
    min_eq_left ((q.boundaries x).bound i)]

theorem answer_mem (inj : Function.Injective key) (x : Snapshot V n) (i : Fin m) (j : Fin n) :
    key j ∈ q.answer key x i ↔ q.pass i (x.val j) = true := by
  rw [answer_output,output,List.mem_map,← prefix_iff]
  constructor
  · rintro ⟨k,h,e⟩
    exact inj e ▸ (prefix_mem _ _).mp h
  · exact fun h => ⟨j,(prefix_mem j _).mpr h,rfl⟩

end Tests
end SSM.OrderedWorkload
#print axioms SSM.OrderedWorkload.Chain.transpose
#print axioms SSM.OrderedWorkload.cuts_endpoint
#print axioms SSM.OrderedWorkload.Tests.boundaries_onto
#print axioms SSM.OrderedWorkload.Tests.answer_output
#print axioms SSM.OrderedWorkload.Tests.answer_mem
