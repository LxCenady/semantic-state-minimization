import RankThreePolynomial
import RationalKernel
import Mathlib.Tactic

/-! Fixed-summary rank characterization, Theorem 12 algebraic middle part.
The model has arbitrary finite control on nonnegative insertion counts. A
row becomes infeasible exactly when a column outside its domain is present.
For history-dependent control, select any canonical history for each count
vector; a correct word implementation induces an instance of this model.
The readout can be arbitrary. This file establishes the count-vector
characterization, not streaming asymptotic state-count bounds. -/
namespace SSM.FixedMatrix
noncomputable section
open scoped BigOperators
open SSM.RationalKernel SSM.RankThreePolynomial

variable {m n : Nat}
abbrev Table (m n : Nat) := Fin m → Fin n → Option ℚ

def form (a : Fin n → ℚ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ j, a j * x j
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

def mask (P : Table m n) (i : Fin m) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun j => if (P i j).isSome then x j else 0

def masked (P : Table m n) (i : Fin m) (a : Fin n → ℚ) : Fin n → ℚ :=
  fun j => if (P i j).isSome then a j else 0

def feasible (P : Table m n) (i : Fin m) (x : Fin n → ℤ) : Prop :=
  ∀ j, x j ≠ 0 → (P i j).isSome

def row (P : Table m n) (i : Fin m) : Fin n → ℚ := fun j => (P i j).getD 0

noncomputable def answer (P : Table m n) (i : Fin m) (x : Fin n → ℤ) : Option ℚ := by
  classical
  exact if feasible P i x then some (form (row P i) (asRat n x)) else none

theorem mask_feasible (P : Table m n) (i : Fin m) (x : Fin n → ℤ) : feasible P i (mask P i x) := by
  intro j h
  by_cases ok : (P i j).isSome
  · exact ok
  · simp [mask,ok] at h

theorem mask_nonneg (P : Table m n) (i : Fin m) (x : Fin n → ℤ) (nonneg : ∀ j, 0 ≤ x j) :
    ∀ j, 0 ≤ mask P i x j := by
  intro j
  by_cases ok : (P i j).isSome <;> simp [mask,ok,nonneg]

theorem mask_form (P : Table m n) (i : Fin m) (a : Fin n → ℚ) (x : Fin n → ℤ) :
    form a (asRat n (mask P i x)) = form (masked P i a) (asRat n x) := by
  change (∑ j, a j * (mask P i x j : ℚ)) = ∑ j, masked P i a j * (x j:ℚ)
  apply Finset.sum_congr rfl
  intro j _
  by_cases ok : (P i j).isSome <;> simp [mask,masked,ok]

theorem row_masked (P : Table m n) (i : Fin m) : masked P i (row P i) = row P i := by
  funext j
  cases e : P i j <;> simp [masked,row,e]

def FixedValid (P : Table m n) (k : Nat) : Prop :=
  ∃ (A : Matrix (Fin k) (Fin n) ℚ) (c : Nat) (control : (Fin n → ℤ) → Fin c)
    (read : (Fin k → ℚ) → Fin c → Fin m → Option ℚ),
    ∀ x : Fin n → ℤ, (∀ j, 0 ≤ x j) → ∀ i,
      read (fun j => form (A j) (asRat n x)) (control x) i = answer P i x

def Completion (P : Table m n) (M : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∀ i j a, P i j = some a → M i j = a

def CompletionRankLE (P : Table m n) (k : Nat) : Prop :=
  ∃ M : Matrix (Fin m) (Fin n) ℚ, M.rank ≤ k ∧ Completion P M

theorem form_basis (a : Fin n → ℚ) (j : Fin n) : form a (Pi.single j 1) = a j := by
  classical
  change (∑ l, a l * (Pi.single j (1:ℚ) : Fin n → ℚ) l) = a j
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

/-- Actual table-level necessity by row-span inclusion on each restricted
column domain, followed by evaluating on standard basis coordinates. -/
theorem fixed_valid_completion (P : Table m n) (k : Nat) (valid : FixedValid P k) : CompletionRankLE P k := by
  classical
  obtain ⟨A,c,ctrl,read,correct⟩ := valid
  have span (i : Fin m) : form (row P i) ∈ Submodule.span ℚ (Set.range (fun l : Fin k => form (masked P i (A l)))) := by
    apply necessary_row_span n k (fun l => form (masked P i (A l))) (form (row P i))
      (List.finRange c) (fun s => by simp) (fun x => ctrl (mask P i x)) (fun z s => (read z s i).getD 0)
    intro x nonneg
    have h := correct (mask P i x) (mask_nonneg P i x nonneg) i
    have ce : (fun j => form (A j) (asRat n (mask P i x))) =
      (fun j => form (masked P i (A j)) (asRat n x)) := funext (fun j => mask_form P i (A j) x)
    rw [ce,answer,if_pos (mask_feasible P i x),mask_form,row_masked] at h
    exact congrArg (fun o => o.getD 0) h
  let coeff (i : Fin m) : Fin k → ℚ := Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (span i))
  let M : Matrix (Fin m) (Fin n) ℚ := fun i j => ∑ l, coeff i l * A l j
  have rank : M.rank ≤ k := by
    exact matrix_rank_of_factors m n k coeff (fun j l => A l j)
  refine ⟨M,rank,?_⟩
  intro i j a entry
  have h := Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (span i))
  have ev := LinearMap.congr_fun h (Pi.single j (1:ℚ))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,form_basis] at ev
  have ok : (P i j).isSome := by simp [entry]
  change (∑ l, coeff i l * A l j) = a
  simpa [masked,row,entry,coeff] using ev

/-- Sufficient: a rank-k completion supplies k counter forms, and a finite
Boolean support mask is enough to decide feasibility. -/
theorem completion_fixed_valid (P : Table m n) (k : Nat) (complete : CompletionRankLE P k) : FixedValid P k := by
  classical
  obtain ⟨M,rank,fit⟩ := complete
  obtain ⟨u,v,factor⟩ := matrix_factors_of_rank m n k M rank
  let A : Matrix (Fin k) (Fin n) ℚ := fun l j => v j l
  let c := Fintype.card (Fin n → Bool)
  let e : (Fin n → Bool) ≃ Fin c := Fintype.equivFin _
  let ctrl (x : Fin n → ℤ) : Fin c := e (fun j => decide (x j ≠ 0))
  let read (z : Fin k → ℚ) (s : Fin c) (i : Fin m) : Option ℚ :=
    if ∀ j, e.symm s j = true → (P i j).isSome then some (∑ l, u i l * z l) else none
  refine ⟨A,c,ctrl,read,?_⟩
  intro x _ i
  have f : (∀ j, e.symm (ctrl x) j = true → (P i j).isSome) ↔ feasible P i x := by
    simp [ctrl,feasible]
  simp only [read,answer,f]
  split <;> rename_i ok
  · congr 1
    change (∑ l, u i l * ∑ j, A l j * (x j:ℚ)) = ∑ j, row P i j * (x j:ℚ)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    have hf : (∑ l, u i l * A l j) = M i j := (factor i j).symm
    rw [hf]
    by_cases zero : x j = 0
    · simp [zero]
    · have yes := ok j zero
      cases ep : P i j with
      | none => simp [ep] at yes
      | some a => simp [row,ep,fit i j a ep]
  · rfl

/-- A k-counter rational summary with finite control for this entire
partial table exists exactly when its rational completion rank is <= k. -/
theorem fixed_summary_iff_completion (P : Table m n) (k : Nat) : FixedValid P k ↔ CompletionRankLE P k :=
  ⟨fixed_valid_completion P k, completion_fixed_valid P k⟩


/-- Enumerate the specified entries of a finite table, clearing denominators
using the rational number's canonical numerator and positive denominator. -/
noncomputable def entries (P : Table m n) : List (Entry m n) :=
  (List.finRange m).flatMap fun i => (List.finRange n).filterMap fun j =>
    (P i j).map fun q => ⟨i,j,q.num,q.den,by exact_mod_cast q.den_nz⟩

theorem entry_membership (P : Table m n) (e : Entry m n) (mem : e ∈ entries P) :
    P e.row e.col = some ((e.num:ℚ)/(e.den:ℚ)) := by
  unfold entries at mem
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hi
  cases h : P i j with
  | none => simp [h] at hj
  | some q =>
    simp [h] at hj
    subst e
    simpa [Rat.num_div_den] using h

theorem listed (P : Table m n) (i : Fin m) (j : Fin n) (q : ℚ) (hit : P i j = some q) :
    ∃ e ∈ entries P, e.row = i ∧ e.col = j ∧ (e.num:ℚ)/(e.den:ℚ) = q := by
  let e : Entry m n := ⟨i,j,q.num,q.den,by exact_mod_cast q.den_nz⟩
  refine ⟨e,?_,rfl,rfl,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨i,by simp,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨j,by simp,by simp [hit,e,entries]⟩
  · exact Rat.num_div_den q

theorem completion_list_equiv (P : Table m n) :
    CompletionRankLE P 3 ↔ RankThreeCompletion m n (entries P) := by
  constructor
  · rintro ⟨M,rank,good⟩
    refine ⟨M,rank,?_⟩
    intro e he
    exact good e.row e.col _ (entry_membership P e he)
  · rintro ⟨M,rank,good⟩
    refine ⟨M,rank,?_⟩
    intro i j a hit
    obtain ⟨e,mem,ei,ej,eq⟩ := listed P i j a hit
    simpa [ei,ej,eq] using good e mem

/-- The reverse direction of Proposition 14 at actual count-vector summary
semantics: three fixed counters with finite control iff the concrete integer
polynomial has a rational zero. No external arithmetic theorem is involved. -/
theorem three_counters_iff_rational_root (P : Table m n) :
    FixedValid P 3 ↔ ∃ a : Var m n → ℚ, evalQ m n a (feasibility m n (entries P)) = 0 :=
  (fixed_summary_iff_completion P 3).trans ((completion_list_equiv P).trans (completion_iff_rational_root m n (entries P)))

end
end SSM.FixedMatrix
#print axioms SSM.FixedMatrix.fixed_summary_iff_completion
#print axioms SSM.FixedMatrix.three_counters_iff_rational_root
