import E84Intervals60
namespace E84.Arith

/-- Both split directions retain a common rational fraction of the ideal
width. No floating-point or independence assumption enters the bound. -/
lemma retain {w z m v : ℕ} (h : w*z ≤ v*m+m) (hw : Q≤w) (hz : 0<z)
    (hm : m ≤ limit) : w*z*(Q-limit) ≤ v*m*Q := by
  have hu : m*Q ≤ w*z*limit :=
    (Nat.mul_le_mul hm (hw.trans (Nat.le_mul_of_pos_right w hz))).trans
      (le_of_eq (Nat.mul_comm ..))
  have ht := Nat.mul_le_mul_right Q h
  have he : Q-limit+limit=Q := Nat.sub_add_cancel (by decide)
  apply Nat.le_of_add_le_add_right (b:=w*z*limit)
  rw [← Nat.mul_add,he]
  rw [Nat.add_mul] at ht
  exact ht.trans (Nat.add_le_add_left hu _)

lemma ratio {m z v w A B : ℕ} (hm : 0<m) (h : w*z*(Q-limit) ≤ v*m*Q)
    (he : m*B=A*z) : w*(Q-limit)*B ≤ v*Q*A := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = w*(Q-limit)*(m*B) := by ring
    _ = w*z*(Q-limit)*A := by rw [he]; ring
    _ ≤ v*m*Q*A := Nat.mul_le_mul_right _ h
    _ = _ := by ring

lemma low {l h m k : ℕ} (v : Ready l h) (hm : m+1≤limit) (hk : k<m) :
    (h-l)*(Q-limit)*m.choose (k+1) ≤ (cut l h m k-l)*Q*(m+1).choose (k+1) := by
  have hu : (h-l)*(m-k) ≤ (cut l h m k-l)*(m+1)+(m+1) := by
    rw [cut,Nat.add_sub_cancel_left]
    exact (Nat.lt_div_mul_add (by omega : 0<m+1)).le
  refine ratio (Nat.succ_pos m) (retain hu (ready v).1 (by omega) hm) ?_
  rw [Nat.mul_comm (m+1),Nat.choose_mul_succ_eq,Nat.succ_sub_succ]

lemma high {l h m k : ℕ} (v : Ready l h) (hm : m+1≤limit) (hk : k<m) :
    (h-l)*(Q-limit)*m.choose k ≤ (h-cut l h m k)*Q*(m+1).choose (k+1) := by
  have h1 := split_good v hm hk
  have ht : (h-l)=(cut l h m k-l)+(h-cut l h m k) := by omega
  have hu : (cut l h m k-l)*(m+1) ≤ (h-l)*(m-k) := by
    rw [cut,Nat.add_sub_cancel_left]
    exact Nat.div_mul_le_self _ _
  have he : (h-l)*(m-k)+(h-l)*(k+1)=(cut l h m k-l)*(m+1)+(h-cut l h m k)*(m+1) := by
    rw [← Nat.mul_add,← Nat.add_mul,← ht,show m-k+(k+1)=m+1 by omega]
  have hv : (h-l)*(k+1) ≤ (h-cut l h m k)*(m+1)+(m+1) := by omega
  exact ratio (Nat.succ_pos m) (retain hv (ready v).1 (by omega) hm) (Nat.succ_mul_choose_eq _ _)

/-- A natural-number form of Bernoulli's inequality. -/
lemma survive (n : ℕ) : Q^n*Q ≤ (Q-limit)^n*Q + n*limit*Q^n := by
  have hq : limit≤Q := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := Nat.mul_le_mul_right Q ih
    have hu := Nat.mul_le_mul_right (limit*Q) (Nat.pow_le_pow_left (Nat.sub_le Q limit) n)
    calc
      _ ≤ ((Q-limit)^n*Q+n*limit*Q^n)*Q := ht
      _ = (Q-limit)^n*((Q-limit)+limit)*Q+n*limit*Q^n*Q := by rw [Nat.sub_add_cancel hq];ring
      _ ≤ (Q-limit)^n*(Q-limit)*Q+Q^n*(limit*Q)+n*limit*Q^n*Q := by
        rw [mul_add ((Q-limit)^n),add_mul,mul_assoc _ limit Q]
        exact Nat.add_le_add_right (Nat.add_le_add_left hu _) _
      _ = _ := by rw [pow_succ,pow_succ]; ring

theorem more_than_half {n : ℕ} (h : n≤limit) : Q^n < 2*(Q-limit)^n := by
  have he : 2*n*limit<Q :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)).trans_lt room
  have hh := Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos (n:=n) qpos)
  apply Nat.lt_of_mul_lt_mul_right (a:=Q)
  linarith only [survive n,hh]
end E84.Arith
