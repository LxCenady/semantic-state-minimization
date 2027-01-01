import E84Arithmetic
namespace E84.Arith
variable {n k l h r v : ℕ} {xs : List Bool}

/-- Exact encoder trace. r counts shifts and v is the terminal width.
Deterministic tails stop without encoding an additional symbol. -/
inductive Run : ℕ → ℕ → ℕ → ℕ → List Bool → ℕ → ℕ → Prop where
  | done {n k l h : ℕ} {xs : List Bool} (p : Ready l h) (e : k=0 ∨ k=n)
      (sz : xs.length=n) (wt : xs.count true=k) : Run n k l h xs 0 (h-l)
  | left {m k l h xs a b r u v} (p : Ready l h) (hk : k<m)
      (s : Normalize l (cut l h m k) a b r)
      (next : Run m (k+1) a b xs u v) : Run (m+1) (k+1) l h (false::xs) (r+u) v
  | right {m k l h xs a b r u v} (p : Ready l h) (hk : k<m)
      (s : Normalize (cut l h m k) h a b r)
      (next : Run m k a b xs u v) : Run (m+1) (k+1) l h (true::xs) (r+u) v

lemma exists_run (p : Ready l h) (hn : n≤limit)
    (sz : xs.length=n) (wt : xs.count true=k) : ∃ r v, Run n k l h xs r v := by
  induction xs generalizing n k l h with
  | nil =>
    refine ⟨_,_,.done p (Or.inl ?_) sz wt⟩
    simpa using wt.symm
  | cons x xs ih =>
    subst n
    by_cases e : k=0 ∨ k=(x::xs).length
    · exact ⟨_,_,.done p e rfl wt⟩
    have he := List.count_le_length (a:=true) (l:=x::xs)
    obtain _|k := k
    · exact False.elim (e (Or.inl rfl))
    simp only [List.length_cons] at hn e he
    have hk : k<xs.length := by omega
    have h1 := split_good p hn hk
    cases x with
    | false =>
      obtain ⟨a,b,r,hr⟩ := normalize (show Valid l (cut l h xs.length k) from
        ⟨h1.1,h1.2.le.trans p.1.2⟩)
      obtain ⟨u,v,hu⟩ := ih (norm_summary hr).1 (by omega) rfl
        (show xs.count true=k+1 by simpa using wt)
      exact ⟨_,_,.left p hk hr hu⟩
    | true =>
      obtain ⟨a,b,r,hr⟩ := normalize (show Valid (cut l h xs.length k) h from ⟨h1.2,p.1.2⟩)
      obtain ⟨u,v,hu⟩ := ih (norm_summary hr).1 (by omega) rfl
        (show xs.count true=k by simpa using wt)
      exact ⟨_,_,.right p hk hr hu⟩

lemma compose {m d w a b u A B : ℕ}
    (hw : w*(Q-limit)*B ≤ d*Q*A) (he : b-a=2^r*d)
    (hu : 2^u*(b-a)*(Q-limit)^m ≤ v*B*Q^m) (hp : 0<B) :
    2^(r+u)*w*(Q-limit)^(m+1) ≤ v*A*Q^(m+1) := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = 2^(r+u)*(Q-limit)^m*(w*(Q-limit)*B) := by rw [pow_succ];ring
    _ ≤ 2^(r+u)*(Q-limit)^m*(d*Q*A) := Nat.mul_le_mul_left _ hw
    _ = (2^u*(b-a)*(Q-limit)^m)*(A*Q) := by rw [he,pow_add];ring
    _ ≤ (v*B*Q^m)*(A*Q) := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [pow_succ];ring

theorem invariant (h0 : Run n k l h xs r v) (hn : n≤limit) :
    v ≤ 4*Q ∧ 2^r*(h-l)*(Q-limit)^n ≤ v*n.choose k*Q^n := by
  induction h0 with
  | @done n k l h xs p e sz wt =>
    refine ⟨(ready p).2,?_⟩
    have he : n.choose k=1 := by rcases e with h|h <;> simp [h]
    rw [pow_zero,one_mul,he,mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le Q limit) _)
  | left p hk s next ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    exact ⟨a,compose (low p hn hk) (norm_summary s).2 b (Nat.choose_pos hk)⟩
  | right p hk s next ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    exact ⟨a,compose (high p hn hk) (norm_summary s).2 b (Nat.choose_pos hk.le)⟩

theorem shift_bound (h0 : Run n k 0 (4*Q) xs r v) (hn : n≤limit) :
    r ≤ bits (n.choose k) := by
  obtain ⟨a,b⟩ := invariant h0 hn
  have hd : 0<4*Q := Nat.mul_pos (by decide) qpos
  have hu : 2^r*Q^n < 2*(n.choose k)*Q^n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=4*Q)
    calc
      _ < 2^r * (2*(Q-limit)^n)*(4*Q) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (more_than_half hn)
          (by positivity)) hd
      _ = 2*(2^r*(4*Q-0)*(Q-limit)^n) := by rw [Nat.sub_zero];ring
      _ ≤ 2*(4*Q*n.choose k*Q^n) := Nat.mul_le_mul_left _ (b.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)))
      _ = _ := by ring
  have hh := Nat.lt_of_mul_lt_mul_right hu
  have he : 2^r < 2^(bits (n.choose k)+1) := by
    rw [pow_succ,mul_comm]
    exact hh.trans_le (Nat.mul_le_mul_left _ (bits_le _))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp he)


/-- Each binary shift either emits a bit and the deferred opposites,
or increments the pending counter. -/
inductive Tally : ℕ → ℕ → ℕ → Prop where
  | empty : Tally 0 0 0
  | out {n p d} (old : Tally n p d) : Tally (n+1) (p+1+d) 0
  | delay {n p d} (old : Tally n p d) : Tally (n+1) p (d+1)

lemma emitted {p d : ℕ} (h : Tally r p d) : p+d=r := by induction h <;> omega

lemma initial : Ready 0 (4*Q) := by unfold Ready Valid origin Q;decide +kernel

def finish (n k p d : ℕ) := if k=0 ∨ k=n then 0 else p+1+(d+1)

theorem terminated {p d : ℕ} (hn : n≤limit) (u : Run n k 0 (4*Q) xs r v)
    (ht : Tally r p d) : finish n k p d ≤ bits (n.choose k)+2 := by
  have he := emitted ht
  have hr := shift_bound u hn
  unfold finish
  split_ifs <;> omega

theorem length_bound (hn : xs.length≤limit) :
    ∃ r v, Run xs.length (xs.count true) 0 (4*Q) xs r v ∧
      ∀ p d, Tally r p d →
        finish xs.length (xs.count true) p d ≤ bits (xs.length.choose (xs.count true))+2 := by
  obtain ⟨r,v,h⟩ := exists_run initial hn (xs:=xs) rfl rfl
  exact ⟨r,v,h,fun _ _ => terminated hn h⟩
end E84.Arith
