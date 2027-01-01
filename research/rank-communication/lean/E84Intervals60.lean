import E84Base
/-! The mathematical renormalization on half-open integer intervals.
No claims about C++ undefined behaviour, allocation or the I/O API. -/
namespace E84.Arith

def Q : ℕ := 2^58
def limit : ℕ := 2^24
lemma qpos : 0<Q := by decide
lemma room : 2*limit*limit < Q := by decide

def Valid (l h : ℕ) := l<h ∧ h≤4*Q
def origin (l h : ℕ) : Option ℕ :=
  if h≤2*Q then some 0 else if 2*Q≤l then some (2*Q) else
    if Q≤l ∧ h≤3*Q then some Q else none
def Ready (l h : ℕ) := Valid l h ∧ origin l h=none

lemma ready {l h : ℕ} (r : Ready l h) : Q ≤ h-l ∧ h-l ≤ 4*Q := by
  obtain ⟨⟨a,b⟩,e⟩ := r
  unfold origin at e
  split_ifs at e
  omega

lemma shift {l h p : ℕ} (v : Valid l h) (o : origin l h=some p) :
    Valid (2*(l-p)) (2*(h-p)) ∧ 2*(h-p)-2*(l-p)=2*(h-l) := by
  unfold Valid at *
  unfold origin at o
  split_ifs at o <;> simp only [Option.some.injEq, reduceCtorEq] at o <;> omega

inductive Normalize : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop {l h} (r : Ready l h) : Normalize l h l h 0
  | emit {l h p a b r} (v : Valid l h) (o : origin l h=some p)
      (tail : Normalize (2*(l-p)) (2*(h-p)) a b r) : Normalize l h a b (r+1)

lemma norm_summary {l h a b r : ℕ} (n : Normalize l h a b r) :
    Ready a b ∧ b-a=2^r*(h-l) := by
  induction n with
  | stop hr => exact ⟨hr,by simp⟩
  | emit v o _ ih =>
    refine ⟨ih.1,?_⟩
    rw [ih.2,(shift v o).2,pow_succ,mul_assoc]

lemma normalize {l h : ℕ} (v : Valid l h) : ∃ a b r,Normalize l h a b r := by
  induction e : 4*Q-(h-l) using Nat.strong_induction_on generalizing l h with
  | h x ih =>
    cases ho : origin l h with
    | none => exact ⟨_,_,_,.stop ⟨v,ho⟩⟩
    | some p =>
      obtain ⟨hv,hw⟩ := shift v ho
      have ht : 4*Q-(2*(h-p)-2*(l-p))<x := by unfold Valid at v hv; omega
      obtain ⟨a,b,r,hr⟩ := ih _ ht hv rfl
      exact ⟨_,_,_,.emit v ho hr⟩

/-- m+1 candidates, k+1 ones, m-k zeros. -/
def cut (l h m k : ℕ) := l + (h-l)*(m-k)/(m+1)

lemma split_good {l h m k : ℕ} (v : Ready l h) (hm : m+1 ≤ limit) (hk : k<m) :
    l<cut l h m k ∧ cut l h m k<h := by
  obtain ⟨hl,hu⟩ := ready v
  have hv : limit ≤ Q := by decide
  have hp : 0<m+1 := by omega
  have ht : 0<(h-l)*(m-k)/(m+1) := Nat.div_pos
    ((hm.trans (hv.trans hl)).trans (Nat.le_mul_of_pos_right _ (by omega))) hp
  have hh : (h-l)*(m-k)/(m+1)<h-l := by
    rw [Nat.div_lt_iff_lt_mul hp]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (qpos.trans_le hl)
  unfold cut
  omega

/-- Multiplication in a split and doubling in an E1/E2/E3 transition fit
the widths of the unsigned intermediate registers. -/
theorem fits_registers {l h m k : ℕ} (v : Valid l h) (hm : m+1 ≤ limit) :
    (h-l)*(m-k)<2^128 ∧ 2*h<2^64 := by
  have ht := Nat.mul_le_mul (le_trans (Nat.sub_le h l) v.2)
    ((Nat.sub_le m k).trans ((Nat.le_succ _).trans hm))
  exact ⟨ht.trans_lt (by decide),(Nat.mul_le_mul_left 2 v.2).trans_lt (by decide)⟩

end E84.Arith
