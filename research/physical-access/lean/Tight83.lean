import Schedule
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
Mix exact addresses with two-page buckets. A common public bijection
splits each address into a bucket number and one distinguishing bit.
The resident state keeps every bucket and the first a distinguishing
bits. Plans use only that state and the bank index. When the selector
arrives, the requested page can be sent in full.
-/

noncomputable section
open scoped Classical

namespace E83.Tight

open E82 Finset

abbrev Bucket (d : ℕ) := Fin (2 ^ (d - 1))
abbrev State (K d a : ℕ) := (Fin K → Bucket d) × (Fin a → Bool)
abbrev Bits (n : ℕ) := Fin (2 ^ n)

variable {P : Type} {K d a : ℕ}

/-- A public pairing of page addresses suffices. -/
def pairing [Fintype P] (hd : 1 ≤ d) (size : Fintype.card P = 2 ^ d) :
    P ≃ Bucket d × Bool :=
  Fintype.equivOfCardEq (by
    rw [size, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ← pow_succ, Nat.sub_add_cancel hd])

theorem state_card (K d a : ℕ) :
    Fintype.card (State K d a) = 2 ^ (K * (d - 1) + a) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm (d - 1), pow_add]

/-- Pack the state into a word of the claimed width. -/
def packState (K d a : ℕ) : State K d a ≃ Bits (K * (d - 1) + a) :=
  Fintype.equivOfCardEq (by rw [state_card, Fintype.card_fin])

def record (e : P ≃ Bucket d × Bool) (ha : a ≤ K) (addr : Fin K → P) : State K d a :=
  (fun i => (e (addr i)).1, fun i => (e (addr (i.castLE ha))).2)

def readSet (e : P ≃ Bucket d × Bool) (c : State K d a) (i : Fin K) : Finset P :=
  if h : i.val < a then {e.symm (c.1 i, c.2 ⟨i.val, h⟩)}
  else {e.symm (c.1 i, false), e.symm (c.1 i, true)}

theorem address_hit (e : P ≃ Bucket d × Bool) (ha : a ≤ K) (addr : Fin K → P)
    (i : Fin K) : addr i ∈ readSet e (record e ha addr) i := by
  unfold readSet
  split
  · rw [mem_singleton]
    exact (e.symm_apply_apply (addr i)).symm
  · rw [mem_insert, mem_singleton]
    change addr i = e.symm ((e (addr i)).1, false) ∨ addr i = e.symm ((e (addr i)).1, true)
    cases h : (e (addr i)).2 with
    | false => exact Or.inl (by rw [← h]; exact (e.symm_apply_apply (addr i)).symm)
    | true => exact Or.inr (by rw [← h]; exact (e.symm_apply_apply (addr i)).symm)

theorem bank_pages (e : P ≃ Bucket d × Bool) (c : State K d a) (i : Fin K) :
    (readSet e c i).card = if i.val < a then 1 else 2 := by
  unfold readSet
  split
  · exact card_singleton _
  · exact card_pair (fun eq => Bool.false_ne_true (congrArg Prod.snd (e.symm.injective eq)))

/-- All state words, including any unused ones, have exactly this total
number of page probes across the K possible requests. -/
theorem total_pages (e : P ≃ Bucket d × Bool) (ha : a ≤ K) (c : State K d a) :
    ∑ i, (readSet e c i).card = 2 * K - a := by
  have count : (∑ i : Fin K, if i.val < a then 1 else 0) = a := by
    rw [sum_boole, Nat.cast_id, ← Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le ha
  have sum : (∑ i, (readSet e c i).card) + a = 2 * K := by
    calc
      _ = ∑ i : Fin K, ((readSet e c i).card + if i.val < a then 1 else 0) := by
        rw [sum_add_distrib, count]
      _ = ∑ _ : Fin K, 2 := by
        apply sum_congr rfl
        intro i _
        rw [bank_pages]
        split <;> rfl
      _ = 2 * K := by simp [Nat.mul_comm]
  omega

/-- Jointly cover all address tuples using exactly the chosen word type. -/
theorem plan_cover [Fintype P] (hd : 1 ≤ d) (size : Fintype.card P = 2 ^ d) (ha : a ≤ K) :
    Schedule.PlanCover (fun R : Finset P => R) (fun j : P => {j})
      (Bits (K * (d - 1) + a)) K := by
  let e := pairing hd size
  let pack := packState K d a
  refine ⟨fun c => readSet e (pack.symm c), fun addr => ⟨pack (record e ha addr), ?_⟩⟩
  intro i
  simp only [Equiv.symm_apply_apply, singleton_subset_iff]
  exact address_hit e ha addr i

/-- The online sender tests membership before reading the requested
page. It sends a fixed dummy value if asked about an inconsistent
state. The decoder receives the page value alone. -/
def mixedCode [Fintype P] (hd : 1 ≤ d) (size : Fintype.card P = 2 ^ d)
    (ha : a ≤ K) (b : ℕ) :
    Joint.Code (fun R : Finset P => R) (fun j : P => {j})
      (Bits b) (Bits b) (Bits (K * (d - 1) + a)) K :=
  let e := pairing hd size
  let pack := packState K d a
  let plan := fun c => readSet e (pack.symm c)
  { install := fun x => pack (record e ha fun i => (x i).1)
    plan := plan
    send := fun c i j v => if j ∈ plan c i then v j else 0
    out := fun _ _ y => y
    localRead := by
      intro c i j x y agree
      by_cases h : j ∈ plan c i
      · simp only [if_pos h]
        exact agree j h
      · simp only [if_neg h]
    ok := by
      intro x i
      dsimp only [plan]
      rw [Equiv.symm_apply_apply, sum_singleton]
      exact if_pos (address_hit e ha (fun i => (x i).1) i) }

theorem code_budget [Fintype P] (hd : 1 ≤ d) (size : Fintype.card P = 2 ^ d)
    (ha : a ≤ K) (b : ℕ) (c : Bits (K * (d - 1) + a)) :
    ∑ i, ((mixedCode hd size ha b).plan c i).card = 2 * K - a :=
  total_pages (pairing hd size) ha ((packState K d a).symm c)

/-- For w=b the storage-plus-total-page objective equals K(d+1).
This identity and the construction do not require a wide-alphabet
hypothesis. Such a hypothesis may be needed by a separate converse. -/
theorem exact_cost (hd : 1 ≤ d) (ha : a ≤ K) :
    K * (d - 1) + a + (2 * K - a) = K * (d + 1) := by
  have h := Nat.mul_le_mul_left K hd
  rw [Nat.mul_one] at h
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  omega

/-- Existence and budget of one and the same zero-error code. -/
theorem achievable [Fintype P] (hd : 1 ≤ d) (size : Fintype.card P = 2 ^ d)
    (ha : a ≤ K) (b : ℕ) :
    ∃ code : Joint.Code (fun R : Finset P => R) (fun j : P => {j})
        (Bits b) (Bits b) (Bits (K * (d - 1) + a)) K,
      (∀ c, ∑ i, (code.plan c i).card = 2 * K - a) ∧
      Fintype.card (Bits (K * (d - 1) + a)) = 2 ^ (K * (d - 1) + a) ∧
      K * (d - 1) + a + (2 * K - a) = K * (d + 1) :=
  ⟨mixedCode hd size ha b, code_budget hd size ha b, Fintype.card_fin _, exact_cost hd ha⟩

/-- Eliminate the number of singleton banks in favor of a prescribed
total budget A between K and 2K. Exactly 2K−A banks use a singleton. -/
theorem at_budget [Fintype P] {A : ℕ} (hd : 1 ≤ d) (size : Fintype.card P = 2 ^ d)
    (lo : K ≤ A) (hi : A ≤ 2 * K) (b : ℕ) :
    ∃ code : Joint.Code (fun R : Finset P => R) (fun j : P => {j})
        (Bits b) (Bits b) (Bits (K * (d + 1) - A)) K,
      ∀ c, ∑ i, (code.plan c i).card = A := by
  have ha : 2 * K - A ≤ K := by omega
  have cost := exact_cost hd ha
  have width : K * (d + 1) - A = K * (d - 1) + (2 * K - A) := by omega
  rw [width]
  exact ⟨mixedCode hd size ha b, fun c => (code_budget hd size ha b c).trans (by omega)⟩

/-- Only installed states need meet this budget. All read subsets are
allowed, including empty ones. -/
def Feasible (P : Type) (K b A S : ℕ) : Prop :=
  ∃ code : Joint.Code (fun R : Finset P => R) (fun j : P => {j}) (Bits b) (Bits b) (Bits S) K,
    ∀ z, ∑ i, (code.plan (code.install z) i).card ≤ A

theorem feasible_at_budget [Fintype P] {A : ℕ} (hd : 1 ≤ d)
    (size : Fintype.card P = 2 ^ d) (lo : K ≤ A) (hi : A ≤ 2 * K) (b : ℕ) :
    Feasible P K b A (K * (d + 1) - A) := by
  obtain ⟨code, legal⟩ := at_budget hd size lo hi b
  exact ⟨code, fun _ => (legal _).le⟩

end E83.Tight

#print axioms E83.Tight.state_card
#print axioms E83.Tight.address_hit
#print axioms E83.Tight.bank_pages
#print axioms E83.Tight.total_pages
#print axioms E83.Tight.plan_cover
#print axioms E83.Tight.code_budget
#print axioms E83.Tight.exact_cost
#print axioms E83.Tight.achievable
#print axioms E83.Tight.at_budget
#print axioms E83.Tight.feasible_at_budget
