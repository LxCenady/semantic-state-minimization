import WindowResidue

/-! A chronological stream of letters or separators. Empty and incomplete
rows are retained. The free histogram never counts across separators. -/
namespace SSM.Rows
open SSM.Window SSM.Exposed
noncomputable section
variable {A E : Type}

abbrev Batch (A : Type) := List (List A)
abbrev Stream (A : Type) := List (Option A)
abbrev Buffer (A : Type) := Batch A × List A

def emit (s : Buffer A) : Option A → Buffer A
  | none => (s.1 ++ [s.2],[])
  | some a => (s.1,s.2 ++ [a])

def scan (x : Stream A) : Buffer A := x.foldl emit ([],[])

def rows (x : Stream A) : Batch A := (scan x).1 ++ [(scan x).2]

def letters (xs : Batch A) := (xs.map List.length).sum

def pooled (K : ℕ) (xs : Batch A) : Table A := (xs.map (hist K)).sum

def score [AddCommMonoid E] (f : List A → E) (xs : Batch A) := (xs.map f).sum

theorem scan_push (x : Stream A) (a : Option A) : scan (x++[a]) = emit (scan x) a := by
  rw [scan,List.foldl_append]; rfl

theorem letters_add (xs ys : Batch A) : letters (xs++ys) = letters xs + letters ys := by
  simp [letters]

theorem pooled_add (K : ℕ) (xs ys : Batch A) :
    pooled K (xs++ys) = pooled K xs + pooled K ys := by simp [pooled]

theorem score_add [AddCommMonoid E] (f : List A → E) (xs ys : Batch A) :
    score f (xs++ys) = score f xs + score f ys := by simp [score]

theorem cost (x : Stream A) : letters (rows x) + (scan x).1.length = x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x a ih =>
    cases a <;> simp [rows,letters,scan_push,emit] at ih ⊢ <;> omega

theorem letters_bound (x : Stream A) : letters (rows x) ≤ x.length := by
  have := cost x
  omega

def serialize (xs : Batch A) : Stream A :=
  xs.flatMap (fun x => x.map some ++ [none])

theorem serialized_cost (xs : Batch A) :
    (serialize xs).length = letters xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [serialize,letters] at ih ⊢
    omega

theorem scan_letters (s : Buffer A) (x : List A) :
    (x.map some).foldl emit s = (s.1,s.2 ++ x) := by
  induction x generalizing s with
  | nil => simp
  | cons a x ih => simp [ih,emit]

theorem scan_serialize (xs ys : Batch A) :
    (serialize xs).foldl emit (ys,[]) = (ys++xs,[]) := by
  induction xs generalizing ys with
  | nil => simp [serialize]
  | cons x xs ih =>
    change ((x.map some ++ [none]) ++ serialize xs).foldl emit _ = _
    simp [List.foldl_append,scan_letters,emit,ih]

theorem rows_serialize (xs : Batch A) : rows (serialize xs) = xs ++ [[]] := by
  simp [rows,scan,scan_serialize]

theorem pooled_serialize (K : ℕ) (xs : Batch A) :
    pooled K (rows (serialize xs)) = pooled K xs := by
  have empty : hist K ([] : List A) = 0 := by funext v; simp [hist,occurs]
  rw [rows_serialize,pooled_add]
  simp [pooled,empty]

theorem score_serialize [AddCommMonoid E] (f : List A → E) (zero : f [] = 0) (xs : Batch A) :
    score f (rows (serialize xs)) = score f xs := by
  rw [rows_serialize,score_add]
  simp [score,zero]

variable [Fintype A] (f : List A → ℤ) {L K N : ℕ}

theorem pooled_error (zero : f [] = 0) (h : Defect f L) (pos : 0 < K) (xs : Batch A) :
    |(K:ℤ) * score f xs - numerator f K (pooled K xs)| ≤ (L:ℤ) * letters xs := by
  induction xs with
  | nil => simp [score,numerator,table,layer,pooled,letters]
  | cons x xs ih =>
    have e := average_error f zero h pos x
    have b : ((x.length - 1 : ℕ) : ℤ) * L ≤ (L:ℤ) * x.length := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.sub_le _ _)) (Int.ofNat_nonneg _)
    change |(K:ℤ) * (f x + score f xs) - numerator f K (hist K x + pooled K xs)| ≤
      (L:ℤ) * ((x.length + letters xs : ℕ) : ℤ)
    rw [numerator_add,Int.natCast_add,mul_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (e.trans b) ih)

theorem pooled_read (zero : f [] = 0) (h : Defect f L) (pos : 0 < K)
    (x : Stream A) (len : x.length ≤ N) :
    read (L*N) K (numerator f K (pooled K (rows x))) (save (L*N) K (score f (rows x))) =
      score f (rows x) := by
  apply exact_read pos
  rw [Int.natCast_mul]
  exact (pooled_error f zero h pos _).trans
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ((letters_bound x).trans len))
      (Int.ofNat_nonneg _))

end
end SSM.Rows
#print axioms SSM.Rows.cost
#print axioms SSM.Rows.rows_serialize
#print axioms SSM.Rows.pooled_error
#print axioms SSM.Rows.pooled_read
