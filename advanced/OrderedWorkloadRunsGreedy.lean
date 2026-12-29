import OrderedWorkloadRuns

/-! Earliest positions form a unique coordinatewise minimum among all
subsequence witnesses, even when a signature occurs many times. -/
namespace SSM.OrderedWorkload.Runs
open List

variable {A : Type} {i j : ℕ} {s w : List A} {p : List ℕ} {a : A}

/-- A subsequence witness with absolute, zero-based positions, starting the scan at i. -/
inductive Pick : ℕ → List A → List A → List ℕ → Prop where
  | nil (i s) : Pick i s [] []
  | take {i s w p} (a : A) : Pick (i+1) s w p → Pick i (a::s) (a::w) (i::p)
  | skip {i s w p} (a : A) : Pick (i+1) s w p → Pick i (a::s) w p

theorem Pick.sub (h : Pick i s w p) : w <+ s := by
  induction h with
  | nil => exact List.nil_sublist _
  | take a _ ih => exact ih.cons₂ a
  | skip a _ ih => exact ih.cons a

theorem Pick.tail (h : Pick i s w p) : Pick i s w.tail p.tail := by
  induction h with
  | nil => exact .nil _ _
  | take a h _ => exact .skip a h
  | skip a _ ih => exact .skip a ih

theorem Pick.length (h : Pick i s w p) : p.length = w.length := by
  induction h <;> simp [*]

theorem Pick.lower (h : Pick i s w p) : ∀ j ∈ p, i ≤ j := by
  induction h with
  | nil => simp
  | take a _ ih => simp only [forall_mem_cons]; exact ⟨le_rfl,fun j hj => (ih j hj).trans' (Nat.le_succ _)⟩
  | skip a _ ih => exact fun j hj => (ih j hj).trans' (Nat.le_succ _)

theorem Pick.sorted (h : Pick i s w p) : p.Sorted (· < ·) := by
  induction h with
  | nil => simp
  | take a h ih => exact List.sorted_cons.mpr ⟨h.lower,ih⟩
  | skip _ _ ih => exact ih

variable [DecidableEq A]

/-- Scan left to right. The output is a complete embedding exactly on subsequences. -/
def greedy (i : ℕ) : List A → List A → List ℕ
  | [], _ => []
  | _::_, [] => []
  | a::s, b::w =>
    if a = b then i :: greedy (i+1) s w else greedy (i+1) s (b::w)

theorem greedy_iff (i : ℕ) (s w : List A) :
    Pick i s w (greedy i s w) ↔ w <+ s := by
  refine ⟨Pick.sub,?_⟩
  induction s generalizing i w with
  | nil =>
    intro h
    have : w = [] := by simpa using h
    subst w
    exact .nil _ _
  | cons a s ih =>
    intro h
    cases w with
    | nil => exact .nil _ _
    | cons b w =>
      rw [greedy]
      split
      · rename_i e
        subst b
        exact .take a (ih _ _ (List.cons_sublist_cons.mp h))
      · rename_i e
        apply Pick.skip
        apply ih
        rcases List.sublist_cons_iff.mp h with hs|⟨z,hz,_⟩
        · exact hs
        · exact False.elim (e (List.cons.inj hz).1.symm)

theorem greedy_le (h : Pick i s w p) : List.Forall₂ (· ≤ ·) (greedy i s w) p := by
  induction s generalizing i w p with
  | nil =>
    cases h
    exact .nil
  | cons a s ih =>
    cases w with
    | nil =>
      have hp : p = [] := List.length_eq_zero_iff.mp h.length
      rw [hp]
      exact .nil
    | cons b w =>
      rw [greedy]
      cases h with
      | take _ h =>
        rw [if_pos rfl]
        exact .cons le_rfl (ih h)
      | skip _ h =>
        split
        · cases p with
          | nil => have hp := h.length; simp at hp
          | cons j p =>
            exact .cons (Nat.le_of_succ_le (h.lower j mem_cons_self)) (ih h.tail)
        · exact ih h

omit [DecidableEq A] in
theorem positions_antisymm {p q : List ℕ}
    (h : List.Forall₂ (· ≤ ·) p q) (g : List.Forall₂ (· ≤ ·) q p) : p = q := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨e,gs⟩ := List.forall₂_cons.mp g
    rw [le_antisymm h e,ih gs]

theorem unique_earliest (i : ℕ) (s w : List A) (sub : w <+ s) :
    ∃! p, Pick i s w p ∧ ∀ q, Pick i s w q → List.Forall₂ (· ≤ ·) p q := by
  have h := (greedy_iff i s w).mpr sub
  exact ⟨_,⟨h,fun _ => greedy_le⟩,fun _ g =>
    positions_antisymm (g.2 _ h) (greedy_le g.1)⟩

end SSM.OrderedWorkload.Runs
#print axioms SSM.OrderedWorkload.Runs.Pick.sorted
#print axioms SSM.OrderedWorkload.Runs.greedy_iff
#print axioms SSM.OrderedWorkload.Runs.unique_earliest
