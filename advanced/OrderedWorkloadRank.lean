import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Fin

/-! Enumerative coding of weakly increasing boundary lengths.
With zero-based coordinates, digit i contributes choose(b[i]+i,i+1).
The decoder below uses bounded greatest search and no choice principle. -/
namespace SSM.OrderedWorkload

/-- Length m, entries in the inclusive interval [0,n]. -/
@[ext] structure Chain (n m : ℕ) where
  atIdx : Fin m → ℕ
  mono : Monotone atIdx
  bound : ∀ i, atIdx i ≤ n

namespace Chain

variable {m n : ℕ}

instance : CoeFun (Chain n m) (fun _ => Fin m → ℕ) := ⟨atIdx⟩

def empty (n : ℕ) : Chain n 0 :=
  ⟨Fin.elim0,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩

def last (b : Chain n (m+1)) := b (Fin.last m)

def init (b : Chain n (m+1)) : Chain b.last m where
  atIdx i := b i.castSucc
  mono := fun _ _ h => b.mono (Fin.castSucc_le_castSucc_iff.mpr h)
  bound _ := b.mono (Fin.le_last _)

def append {t : ℕ} (b : Chain t m) (h : t ≤ n) : Chain n (m+1) where
  atIdx := Fin.snoc (α := fun _ => ℕ) b.atIdx t
  mono := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc]; exact b.bound i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge hij (Fin.castSucc_lt_last _))
      | cast i =>
        rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact b.mono (Fin.castSucc_le_castSucc_iff.mp hij)
  bound := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact h
    | cast i => rw [Fin.snoc_castSucc]; exact (b.bound i).trans h

def rank (b : Chain n m) : ℕ :=
  ∑ i : Fin m, Nat.choose (b i + i.val) (i.val + 1)

/-- Start of the block whose largest boundary is t, with m earlier entries. -/
def start (m t : ℕ) := (t + m).choose (m + 1)

theorem next_start (m t : ℕ) :
    start m (t+1) = (t+m).choose m + start m t := by
  unfold start
  rw [show t + 1 + m = t + m + 1 by omega,Nat.choose_succ_succ']

theorem start_mono (m : ℕ) : Monotone (start m) :=
  fun _ _ h => Nat.choose_le_choose _ (Nat.add_le_add_right h m)

theorem rank_step (b : Chain n (m+1)) :
    b.rank = b.init.rank + start m b.last := by
  rw [rank,Fin.sum_univ_castSucc]
  rfl

theorem rank_append {t : ℕ} (b : Chain t m) (h : t ≤ n) :
    (b.append h).rank = b.rank + start m t := by
  rw [rank,Fin.sum_univ_castSucc]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last]
  rfl

theorem rank_lt (b : Chain n m) : b.rank < (n+m).choose m := by
  induction m generalizing n with
  | zero => simp [rank]
  | succ m ih =>
    have h := ih b.init
    have hlast : b.last ≤ n := b.bound _
    have hle := start_mono m (Nat.succ_le_succ hlast)
    rw [next_start m b.last] at hle
    rw [rank_step,show n + (m+1) = n+1+m by omega]
    exact lt_of_lt_of_le (Nat.add_lt_add_right h _) hle

def code (b : Chain n m) : Fin ((n+m).choose m) := ⟨b.rank,b.rank_lt⟩

theorem in_block (b : Chain n (m+1)) :
    start m b.last ≤ b.rank ∧ b.rank < start m (b.last+1) := by
  rw [rank_step,next_start]
  exact ⟨Nat.le_add_left _ _,Nat.add_lt_add_right b.init.rank_lt _⟩

theorem rank_injective : Function.Injective (rank (n:=n) (m:=m)) := by
  induction m generalizing n with
  | zero =>
    intro x y _
    exact Chain.ext (funext fun i => Fin.elim0 i)
  | succ m ih =>
    intro x y e
    have last_le (a b : Chain n (m+1)) (eq : a.rank = b.rank) : a.last ≤ b.last := by
      by_contra! h
      exact (not_lt_of_ge ((start_mono m h).trans a.in_block.1)) (eq ▸ b.in_block.2)
    have l := le_antisymm (last_le x y e) (last_le y x e.symm)
    have p : ∀ i : Fin m, x i.castSucc = y i.castSucc := by
      let y' : Chain x.last m := ⟨y.init.atIdx,y.init.mono,fun i => (y.init.bound i).trans l.ge⟩
      have ey : y'.rank = y.init.rank := rfl
      rw [rank_step,rank_step y,congrArg (start m) l] at e
      have q : x.init = y' := ih (by rw [ey]; exact Nat.add_right_cancel e)
      exact fun i => congrArg (fun b : Chain x.last m => b i) q
    apply Chain.ext
    funext i
    induction i using Fin.lastCases with
    | last => exact l
    | cast i => exact p i

/-- Pick the last digit. The search is restricted to possible prefix lengths. -/
def digit (n m r : ℕ) := Nat.findGreatest (fun t => start m t ≤ r) n

theorem digit_le (n m r : ℕ) : digit n m r ≤ n := Nat.findGreatest_le _

theorem digit_spec (n m r : ℕ) (hr : r < (n+(m+1)).choose (m+1)) :
    start m (digit n m r) ≤ r ∧ r < start m (digit n m r + 1) := by
  refine ⟨Nat.findGreatest_spec (P:=fun t => start m t ≤ r) (Nat.zero_le n) (by simp [start]),?_⟩
  have bd := digit_le n m r
  rcases bd.eq_or_lt with h | h
  · rw [h]
    unfold start
    rwa [show n + 1 + m = n + (m+1) by omega]
  · by_contra! bad
    have hbad : digit n m r + 1 ≤ digit n m r :=
      Nat.le_findGreatest (P:=fun t => start m t ≤ r) h bad
    omega

def unrank (n : ℕ) : (m : ℕ) → ℕ → Chain n m
  | 0, _ => empty n
  | m+1, r =>
    let t := digit n m r
    append (unrank t m (r - start m t)) (digit_le n m r)

theorem rank_unrank (n m r : ℕ) (hr : r < (n+m).choose m) :
    (unrank n m r).rank = r := by
  induction m generalizing n r with
  | zero => simp at hr; simp [unrank,rank,hr]
  | succ m ih =>
    obtain ⟨lo,hi⟩ := digit_spec n m r hr
    rw [next_start] at hi
    rw [unrank,rank_append,ih _ _ (by omega),Nat.sub_add_cancel lo]

def colex (n m : ℕ) : Chain n m ≃ Fin ((n+m).choose m) where
  toFun := code
  invFun r := unrank n m r.val
  left_inv b := rank_injective (rank_unrank n m b.rank b.rank_lt)
  right_inv r := Fin.ext (rank_unrank n m r.val r.isLt)

end Chain
end SSM.OrderedWorkload
#print axioms SSM.OrderedWorkload.Chain.rank_injective
#print axioms SSM.OrderedWorkload.Chain.rank_unrank
#print axioms SSM.OrderedWorkload.Chain.colex
