import FixedMatrix

/-! Bridge between actual word histories and the count-vector model used
in FixedMatrix. A canonical realizing word exists for every nonnegative
integer count vector, and the support-bit state used by the constructive
upper bound has an online update. Remaining asymptotic state counts are
not asserted here. -/
namespace SSM.StreamingBridge
open SSM.FixedMatrix SSM.RationalKernel SSM.RankThreePolynomial
open scoped BigOperators

variable {m n : Nat}

def counts (w : List (Fin n)) : Fin n → ℤ := fun j => (w.count j : ℤ)

def canonical (x : Fin n → ℤ) : List (Fin n) :=
  (List.finRange n).flatMap fun j => List.replicate (x j).toNat j

theorem canonical_count (x : Fin n → ℤ) (nn : ∀ j, 0 ≤ x j) : counts (canonical x) = x := by
  funext j
  have helper : ∀ js : List (Fin n), js.Nodup →
      ((js.flatMap fun i => List.replicate (x i).toNat i).count j) = if j ∈ js then (x j).toNat else 0 := by
    intro js nd
    induction js with
    | nil => simp
    | cons a as ih =>
      have h := List.nodup_cons.mp nd
      simp only [List.flatMap_cons,List.count_append,ih h.2]
      by_cases eq : a = j
      · subst a
        simp [h.1]
      · simp [List.count_replicate,eq,Ne.symm eq]
  unfold counts canonical
  rw [helper _ (List.nodup_finRange n)]
  simp [Int.toNat_of_nonneg (nn j)]

def updateSupport (s : Fin n → Bool) (a : Fin n) : Fin n → Bool := fun j => s j || decide (j = a)

def supportRun (w : List (Fin n)) : Fin n → Bool := w.foldl updateSupport (fun _ => false)

theorem update_support_correct (w : List (Fin n)) : ∀ j, supportRun w j = decide (counts w j ≠ 0) := by
  intro j
  induction w using List.reverseRecOn with
  | nil => simp [supportRun,counts]
  | append_singleton w a ih =>
    rw [supportRun,List.foldl_append]
    change updateSupport (supportRun w) a j = decide (counts (w++[a]) j ≠ 0)
    simp only [updateSupport,ih,counts,List.count_append,List.count_cons,List.count_nil,Nat.add_zero]
    by_cases h : j=a
    · subst a; simp; omega
    · simp [h,Ne.symm h]

/-- A correct history-dependent encoder with finitely many control labels
induces a correct count-vector encoder, by reading the canonical word. -/
theorem words_to_counts (P : Table m n) (k : Nat)
    (A : Matrix (Fin k) (Fin n) ℚ) (c : Nat)
    (control : List (Fin n) → Fin c) (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ)
    (correct : ∀ w i, read (fun j => form (A j) (asRat n (counts w))) (control w) i = answer P i (counts w)) :
    FixedValid P k := by
  refine ⟨A,c,fun x => control (canonical x),read,?_⟩
  intro x nn i
  have h := correct (canonical x) i
  rwa [canonical_count x nn] at h


/-- Actual online word model: one fixed rational matrix of counters, initial
finite control label, deterministic label update on each incoming letter. -/
def StreamingValid (P : Table m n) (k : Nat) : Prop :=
  ∃ (A : Matrix (Fin k) (Fin n) ℚ) (c : Nat) (init : Fin c)
    (update : Fin c → Fin n → Fin c) (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ),
    ∀ w i, read (fun j => form (A j) (asRat n (counts w))) (w.foldl update init) i = answer P i (counts w)

theorem counter_update (A : Matrix (Fin k) (Fin n) ℚ) (w : List (Fin n)) (a : Fin n) (j : Fin k) :
    form (A j) (asRat n (counts (w++[a]))) = form (A j) (asRat n (counts w)) + A j a := by
  have eq : asRat n (counts (w++[a])) = asRat n (counts w) + Pi.single a 1 := by
    funext i
    by_cases h : i=a
    · subst i; simp [asRat,counts]
    · simp [asRat,counts,h,Ne.symm h,Pi.single_eq_of_ne h]
  rw [eq,map_add,form_basis]

theorem streaming_summary_iff_completion (P : Table m n) (k : Nat) : StreamingValid P k ↔ CompletionRankLE P k := by
  classical
  constructor
  · rintro ⟨A,c,init,update,read,ok⟩
    exact fixed_valid_completion P k (words_to_counts P k A c (fun w => w.foldl update init) read ok)
  · rintro ⟨M,rank,fit⟩
    obtain ⟨u,v,factor⟩ := matrix_factors_of_rank m n k M rank
    let A : Matrix (Fin k) (Fin n) ℚ := fun l j => v j l
    let c := Fintype.card (Fin n → Bool)
    let e : (Fin n → Bool) ≃ Fin c := Fintype.equivFin _
    let init := e (fun _ => false)
    let update (s : Fin c) (a : Fin n) := e (updateSupport (e.symm s) a)
    let read (z : Fin k → ℚ) (s : Fin c) (i : Fin m) : Option ℚ :=
      if ∀ j, e.symm s j = true → (P i j).isSome then some (∑ l, u i l * z l) else none
    refine ⟨A,c,init,update,read,?_⟩
    have state (w : List (Fin n)) : w.foldl update init = e (supportRun w) := by
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        rw [List.foldl_append]
        simp only [List.foldl_cons,List.foldl_nil,ih,update,Equiv.symm_apply_apply]
        simp [supportRun,List.foldl_append]
    intro w i
    rw [state]
    have f : (∀ j, e.symm (e (supportRun w)) j = true → (P i j).isSome) ↔ feasible P i (counts w) := by
      simp [update_support_correct,feasible]
    simp only [read,answer,f]
    split <;> rename_i ok
    · congr 1
      change (∑ l, u i l * ∑ j, A l j * (counts w j:ℚ)) = ∑ j, row P i j * (counts w j:ℚ)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      have hf : (∑ l, u i l * A l j) = M i j := (factor i j).symm
      rw [hf]
      by_cases zero : counts w j = 0
      · simp [zero]
      · have yes := ok j zero
        cases ep : P i j with
        | none => simp [ep] at yes
        | some a => simp [row,ep,fit i j a ep]
    · rfl

/-- Actual word-stream semantics connected all the way to a concrete rational
root condition for three counters. This is the semantic reverse reduction
and excludes any mere snapshot reinterpretation of finite control. -/
theorem streaming_three_counters_iff_rational_root (P : Table m n) :
    StreamingValid P 3 ↔ ∃ a : Var m n → ℚ, evalQ m n a (feasibility m n (entries P)) = 0 :=
  (streaming_summary_iff_completion P 3).trans ((completion_list_equiv P).trans (completion_iff_rational_root m n (entries P)))

end SSM.StreamingBridge
#print axioms SSM.StreamingBridge.canonical_count
#print axioms SSM.StreamingBridge.update_support_correct
#print axioms SSM.StreamingBridge.words_to_counts
#print axioms SSM.StreamingBridge.counter_update
#print axioms SSM.StreamingBridge.streaming_three_counters_iff_rational_root
