import WindowHistogram

/-! The numerator of the cut average is a deterministic sum of truncated
windows. The proof counts every internal cut exactly once. -/
namespace SSM.Window
open SSM.Exposed
noncomputable section
variable {A : Type}

def blocks (f : List A → ℤ) (K : ℕ) : List A → ℤ
  | [] => 0
  | a::x => f ((a::x).take K) + blocks f K x

def front (f : List A → ℤ) (K : ℕ) (x : List A) :=
  ∑ i ∈ Finset.range K, f (x.take i)

def back (f : List A → ℤ) (K : ℕ) (x : List A) :=
  ∑ i ∈ Finset.range K, f (x.drop i)

variable (f : List A → ℤ)

theorem numerator_windows [Fintype A] (zero : f [] = 0) (K : ℕ) (x : List A) :
    numerator f K (hist K x) = front f K x + blocks f K x := by
  induction x with
  | nil => simp [numerator,table_nil,front,blocks,zero]
  | cons a x ih =>
    have change : numerator f K (hist K (a::x)) - numerator f K (hist K x) =
        (∑ i ∈ Finset.range K, f ((a::x).take (i+1))) - front f K x := by
      rw [numerator,numerator,front,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [table_cons f (Finset.mem_range.mp hi),delta,List.take_succ_cons,List.tail_cons]
    have slide := Finset.sum_range_sub (fun i => f ((a::x).take i)) K
    rw [Finset.sum_sub_distrib,List.take_zero,zero,sub_zero] at slide
    rw [ih] at change
    rw [blocks,front]
    omega

/-- L controls the discrepancy at a single concatenation. -/
def Defect (L : ℕ) : Prop :=
  ∀ x y, |f (x++y) - f x - f y| ≤ (L : ℤ)

variable {L : ℕ}

theorem cut (h : Defect f L) (i : ℕ) (x : List A) :
    |f x - f (x.take i) - f (x.drop i)| ≤ (L : ℤ) := by
  simpa only [List.take_append_drop] using h (x.take i) (x.drop i)

theorem back_push (K : ℕ) (a : A) (x : List A) :
    back f K (a::x) = f (a::x) + back f K x - f ((a::x).drop K) := by
  have e := Finset.sum_range_sub (fun i => f ((a::x).drop i)) K
  simp only [Finset.sum_sub_distrib,List.drop_succ_cons,List.drop_zero] at e
  unfold back
  omega

theorem back_error (zero : f [] = 0) (h : Defect f L) (K : ℕ) (x : List A) :
    |back f K x - blocks f K x| ≤ ((x.length - K : ℕ) : ℤ) * L := by
  induction x with
  | nil => simp [back,blocks,zero]
  | cons a x ih =>
    rw [back_push,blocks]
    have e : f (a::x) + back f K x - f ((a::x).drop K) -
        (f ((a::x).take K) + blocks f K x) =
        (back f K x - blocks f K x) +
          (f (a::x) - f ((a::x).take K) - f ((a::x).drop K)) := by abel
    rw [e]
    by_cases le : (a::x).length ≤ K
    · rw [List.take_of_length_le le,List.drop_eq_nil_of_le le,zero,sub_self,sub_zero,add_zero]
      have eq : (a::x).length - K = x.length - K := by simp at le ⊢; omega
      rw [eq]
      exact ih
    · have eq : (a::x).length - K = x.length - K + 1 := by
        rw [List.length_cons] at le ⊢
        omega
      rw [eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add ih (cut f h K (a::x)))

theorem front_error (zero : f [] = 0) (h : Defect f L) (K : ℕ) (x : List A) :
    |(K : ℤ) * f x - front f K x - back f K x| ≤
      ((min (K-1) (x.length-1) : ℕ) : ℤ) * L := by
  induction K with
  | zero => simp [front,back]
  | succ K ih =>
    have e : ((K+1 : ℕ) : ℤ) * f x - front f (K+1) x - back f (K+1) x =
        ((K : ℤ) * f x - front f K x - back f K x) +
          (f x - f (x.take K) - f (x.drop K)) := by
      simp only [front,back,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
    rw [e]
    by_cases mid : 0 < K ∧ K < x.length
    · have bump : min (K+1-1) (x.length-1) = min (K-1) (x.length-1) + 1 := by omega
      rw [bump,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add ih (cut f h K x))
    · have same : min (K+1-1) (x.length-1) = min (K-1) (x.length-1) := by omega
      have z : f x - f (x.take K) - f (x.drop K) = 0 := by
        rcases (show K = 0 ∨ x.length ≤ K by omega) with eq|le
        · simp [eq,zero]
        · rw [List.take_of_length_le le,List.drop_eq_nil_of_le le,zero,sub_self,sub_zero]
      rw [same,z,add_zero]
      exact ih

theorem average_error [Fintype A] (zero : f [] = 0) (h : Defect f L)
    {K : ℕ} (pos : 0 < K) (x : List A) :
    |(K : ℤ) * f x - numerator f K (hist K x)| ≤ ((x.length - 1 : ℕ) : ℤ) * L := by
  rw [numerator_windows f zero]
  have e : (K : ℤ) * f x - (front f K x + blocks f K x) =
      ((K : ℤ) * f x - front f K x - back f K x) + (back f K x - blocks f K x) := by abel
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (front_error f zero h K x)
    (back_error f zero h K x)).trans ?_)
  rw [← add_mul,← Nat.cast_add,show min (K-1) (x.length-1) + (x.length-K) = x.length-1 by omega]

end
end SSM.Window
#print axioms SSM.Window.numerator_windows
#print axioms SSM.Window.average_error
