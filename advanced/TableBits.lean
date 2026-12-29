import Example13
import FutureTestsBits

/-! Integer budgets in Theorem 12 and Example 13. The unrestricted decoder
need only work up to N. Every fixed candidate is required to work at all
lengths, even when we minimize its number of labels at just one horizon.
We also exhibit a single fixed candidate achieving the rate for every N. -/
namespace SSM.TableBits
noncomputable section
open SSM.Growth SSM.Adaptive SSM.StreamingBridge SSM.FixedMatrix
open Real
open scoped Classical
variable {m n : ℕ} (P : Table m n)

/-- The count includes all prefixes through the chosen horizon. -/
def freeCounts (N : ℕ) : Set ℕ :=
  {z | ∃ (B : Type) (d : DecidableEq B) (init : B) (u : B → Fin n → B) (read : B → Fin m → Option ℚ),
    (∀ w : List (Fin n), w.length ≤ N → ∀ i, read (w.foldl u init) i = answer P i (counts w)) ∧
    @reached n B d (fun w => w.foldl u init) N = z}

/-- We can give the lower bound every possible history-dependent control
label. The matching witness below uses a finite online label transition. -/
def fixedCounts (N : ℕ) : Set ℕ :=
  {z | ∃ (k c : ℕ) (A : Matrix (Fin k) (Fin n) ℚ) (ctrl : List (Fin n) → Fin c)
      (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ),
    (∀ w i, read (totals A w) (ctrl w) i = answer P i (counts w)) ∧
    reached (configurations A ctrl) N = z}

def budgets (S : Set ℕ) : Set ℕ := {b | ∃ z ∈ S, z ≤ 2^b}
def cost (S : Set ℕ) : ℕ := Nat.clog 2 (sInf S)

theorem cost_least (S : Set ℕ) (h : S.Nonempty) : IsLeast (budgets S) (cost S) := by
  have two : 1 < (2 : ℕ) := by decide
  refine ⟨⟨_,Nat.sInf_mem h,Nat.le_pow_clog two _⟩,?_⟩
  rintro b ⟨z,hz,le⟩
  exact (Nat.le_pow_iff_clog_le two).mp ((Nat.sInf_le hz).trans le)

theorem free_optimal (N : ℕ) : IsLeast (freeCounts P N) (reached (profile P) N) := by
  constructor
  · refine ⟨Fin m → Option ℚ,inferInstance,profile P [],step P,id,?_,?_⟩
    · intro w _ i
      rw [online]
      rfl
    · simp only [online]
  · rintro z ⟨B,d,init,u,read,ok,rfl⟩
    letI := d
    exact (optimal P N init u read ok).2

theorem fixed_nonempty (N : ℕ) : (fixedCounts P N).Nonempty := by
  obtain ⟨r,hr⟩ := least_exists P
  obtain ⟨A,c,init,u,read,_,ok,_⟩ := (best_fixed P r hr).2
  exact ⟨_,r,c,A,(fun w => w.foldl u init),read,ok,rfl⟩

theorem least (N : ℕ) :
    IsLeast (budgets (freeCounts P N)) (cost (freeCounts P N)) ∧
    IsLeast (budgets (fixedCounts P N)) (cost (fixedCounts P N)) :=
  ⟨cost_least _ ⟨_,(free_optimal P N).1⟩,cost_least _ (fixed_nonempty P N)⟩

def Rate (f : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |(f N : ℝ) - (r : ℝ) * (log ((N:ℝ)+1) / log 2)| ≤ C

theorem of_counts (s : ℕ → ℕ) (r L U : ℕ)
    (h : ∀ N, (N+1)^r ≤ L * s N ∧ s N ≤ U*(N+1)^r) :
    Rate (fun N => Nat.clog 2 (s N)) r := by
  have two : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(|log L| + |log U| + log 2) / log 2,by positivity,?_⟩
  intro N
  have lp : 0 < L * s N := lt_of_lt_of_le (by positivity) (h N).1
  have hl : 0 < L := Nat.pos_of_ne_zero (fun e => by simp [e] at lp)
  have hs : 0 < s N := Nat.pos_of_ne_zero (fun e => by simp [e] at lp)
  have hu : 0 < U := Nat.pos_of_ne_zero (fun e => by
    have hup := hs.trans_le (h N).2
    simp [e] at hup)
  have low : ((N:ℝ)+1)^r ≤ L * (s N:ℝ) := by exact_mod_cast (h N).1
  have high : (s N:ℝ) ≤ U * ((N:ℝ)+1)^r := by exact_mod_cast (h N).2
  have l := log_le_log (by positivity) low
  have u := log_le_log (by positivity) high
  rw [log_mul (by positivity) (by positivity),log_pow] at l u
  obtain ⟨bl,bu⟩ := SSM.FutureTests.clog_bound _ hs
  rw [← mul_div_assoc,le_div_iff₀ two]
  rw [← abs_of_pos two,← abs_mul,abs_of_pos two,sub_mul,div_mul_cancel₀ _ two.ne',abs_le]
  constructor <;> linarith [le_abs_self (log L),le_abs_self (log U),
    abs_nonneg (log L),abs_nonneg (log U)]

theorem unrestricted : Rate (fun N => cost (freeCounts P N)) (q P) := by
  obtain ⟨C,h⟩ := unrestricted_growth P
  have he : ∀ N, sInf (freeCounts P N) = reached (profile P) N := fun N =>
    le_antisymm (Nat.sInf_le (free_optimal P N).1)
      ((free_optimal P N).2 (Nat.sInf_mem ⟨_,(free_optimal P N).1⟩))
  apply of_counts (fun N => sInf (freeCounts P N)) (q P) ((q P+1)^q P) C
  intro N
  rw [he]
  exact h N

theorem fixed {r : ℕ} (hr : LeastRank P r) :
    Rate (fun N => cost (fixedCounts P N)) r ∧
    ∃ (A : Matrix (Fin r) (Fin n) ℚ) (c : ℕ) (init : Fin c)
      (u : Fin c → Fin n → Fin c) (read : (Fin r → ℚ) → Fin c → Fin m → Option ℚ),
      A.rank = r ∧ (∀ w i, read (totals A w) (w.foldl u init) i = answer P i (counts w)) ∧
      Rate (fun N => Nat.clog 2 (reached (configurations A (fun w => w.foldl u init)) N)) r := by
  obtain ⟨A,c,init,u,read,rk,ok,C,h⟩ := (best_fixed P r hr).2
  refine ⟨?_,A,c,init,u,read,rk,ok,of_counts _ r ((r+1)^r) C h⟩
  apply of_counts (fun N => sInf (fixedCounts P N)) r ((n+1)^n) C
  intro N
  constructor
  · obtain ⟨k,c',A',ctrl,read',ok',eq⟩ := Nat.sInf_mem (fixed_nonempty P N)
    rw [← eq]
    exact SSM.Example13.all_fixed_lower P hr A' ctrl read' ok' N
  · exact le_trans (Nat.sInf_le (s := fixedCounts P N)
      ⟨r,c,A,(fun w => w.foldl u init),read,ok,rfl⟩) (h N).2

theorem example13_bits :
    Rate (fun N => cost (freeCounts SSM.Example13.P N)) 1 ∧
    Rate (fun N => cost (fixedCounts SSM.Example13.P N)) 2 := by
  obtain ⟨h1,h2,_⟩ := SSM.Example13.separation
  exact ⟨h1 ▸ unrestricted SSM.Example13.P,(fixed _ h2).1⟩

end
end SSM.TableBits

#print axioms SSM.TableBits.least
#print axioms SSM.TableBits.unrestricted
#print axioms SSM.TableBits.fixed
#print axioms SSM.TableBits.example13_bits
