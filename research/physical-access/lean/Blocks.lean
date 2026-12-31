import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Exact storage versus one refill, for independent fixed-width blocks.

The entire body is arbitrary. The storage map sees the body before
the query is known. The sender can inspect the whole body and the
query, whereas the decoder only sees the stored bits, the query and
the reply. A sender that also reads the stored bits is included by
composition with the storage map. Both fields have fixed widths, so
unused bits can be padded. No extra length, metadata or other side
channel is supplied. The protocol must succeed on every body and index.
-/

namespace E82.Blocks

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Body (K w : ℕ) := Fin K → Bits w

/-- Neither encoder has a locality or linearity restriction. -/
def Feasible (K w S b : ℕ) : Prop :=
  ∃ (store : Body K w → Bits S) (send : Body K w → Fin K → Bits b)
    (decode : Bits S → Fin K → Bits b → Bits w),
    ∀ x i, decode (store x) i (send x i) = x i

variable {K w S b : ℕ}

/-- Collecting all possible one-query replies is a counting argument.
Only the single reply selected by the query is sent in an actual run. -/
theorem transcript_injective (store : Body K w → Bits S)
    (send : Body K w → Fin K → Bits b) (decode : Bits S → Fin K → Bits b → Bits w)
    (ok : ∀ x i, decode (store x) i (send x i) = x i) :
    Function.Injective (fun x => (store x, send x)) := by
  intro x y h
  have hs : store x = store y := congrArg Prod.fst h
  have hm : send x = send y := congrArg Prod.snd h
  funext i
  rw [← ok x i, ← ok y i, hs, hm]

/-- Counting all input bodies and all possible transcripts in bits. -/
theorem lower_bound (h : Feasible K w S b) : K * w ≤ S + K * b := by
  obtain ⟨store, send, decode, ok⟩ := h
  have hc := Fintype.card_le_of_injective _ (transcript_injective store send decode ok)
  simp only [Body, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul, ← pow_add] at hc
  rw [Nat.mul_comm K w, Nat.mul_comm K b]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- Lay out the first w-b bits of every block in consecutive rows.
Any spare positions are filled with zero. -/
def prefixStore (S b : ℕ) (x : Body K w) : Bits S := fun j =>
  if hj : j.val < K * (w - b) then
    let p := finProdFinEquiv.symm (⟨j.val, hj⟩ : Fin (K * (w - b)))
    x p.1 (Fin.castLE (Nat.sub_le w b) p.2)
  else false

/-- Send the queried block's remaining bits, with zero padding for b > w. -/
def suffixSend (b : ℕ) (x : Body K w) (i : Fin K) : Bits b := fun j =>
  if hj : w - b + j.val < w then x i ⟨w - b + j.val, hj⟩ else false

/-- The bit positions used by this decoder depend only on public parameters
and the queried index. -/
def assemble (fits : K * (w - b) ≤ S) (state : Bits S) (i : Fin K) (msg : Bits b) :
    Bits w := fun j =>
  if hj : j.val < w - b then
    state (Fin.castLE fits (finProdFinEquiv (i, ⟨j.val, hj⟩)))
  else
    msg ⟨j.val - (w - b), by omega⟩

theorem read_prefix (fits : K * (w - b) ≤ S) (x : Body K w)
    (i : Fin K) (j : Fin (w - b)) :
    prefixStore S b x (Fin.castLE fits (finProdFinEquiv (i, j))) =
      x i (Fin.castLE (Nat.sub_le w b) j) := by
  unfold prefixStore
  have h : (Fin.castLE fits (finProdFinEquiv (i, j))).val < K * (w - b) :=
    (finProdFinEquiv (i, j)).isLt
  rw [dif_pos h]
  change x (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (Fin.castLE _ (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
  rw [Equiv.symm_apply_apply]

theorem assemble_correct (fits : K * (w - b) ≤ S) (x : Body K w) (i : Fin K) :
    assemble fits (prefixStore S b x) i (suffixSend b x i) = x i := by
  funext j
  unfold assemble
  by_cases hj : j.val < w - b
  · rw [dif_pos hj, read_prefix]
    rfl
  · rw [dif_neg hj]
    have he := Nat.add_sub_of_le (Nat.le_of_not_lt hj)
    unfold suffixSend
    dsimp only
    rw [dif_pos (show w - b + (j.val - (w - b)) < w by omega)]
    apply congrArg (x i)
    exact Fin.ext he

/-- A concrete protocol meeting the bound, including zero-width cases. -/
theorem achievable (fits : K * (w - b) ≤ S) : Feasible K w S b :=
  ⟨prefixStore S b, suffixSend b, assemble fits, assemble_correct fits⟩

/-- The complete frontier. The forward direction applies to arbitrary
cross-block codes. The reverse direction even works with uncoded prefixes. -/
theorem feasible_iff : Feasible K w S b ↔ K * w ≤ S + K * b := by
  refine ⟨lower_bound, fun h => achievable ?_⟩
  rwa [Nat.mul_sub, Nat.sub_le_iff_le_add]

theorem storage_iff : Feasible K w S b ↔ K * (w - b) ≤ S := by
  rw [feasible_iff, Nat.mul_sub, Nat.sub_le_iff_le_add]

theorem min_storage (K w b : ℕ) :
    IsLeast {S | Feasible K w S b} (K * (w - b)) :=
  ⟨achievable le_rfl, fun _ h => storage_iff.mp h⟩

/-- Division rounds down. Natural-number subtraction saturates at zero. -/
theorem min_refill_iff (hK : 0 < K) : Feasible K w S b ↔ w - S / K ≤ b := by
  rw [storage_iff, Nat.mul_comm, ← Nat.le_div_iff_mul_le hK,
    Nat.sub_le_iff_le_add, Nat.sub_le_iff_le_add']

theorem min_refill (w S : ℕ) (hK : 0 < K) :
    IsLeast {b | Feasible K w S b} (w - S / K) :=
  ⟨(min_refill_iff hK).mpr le_rfl, fun _ h => (min_refill_iff hK).mp h⟩

/-- Every leftover r < K gives the same worst-case width as zero leftover. -/
theorem refill_plateau (w q : ℕ) {r : ℕ} (hr : r < K) :
    IsLeast {b | Feasible K w (K * q + r) b} (w - q) := by
  have hK := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  simpa only [Nat.mul_add_div hK, Nat.div_eq_of_lt hr, Nat.add_zero] using
    min_refill w (K * q + r) hK

theorem zero_refill_iff : Feasible K w S 0 ↔ K * w ≤ S := by
  rw [storage_iff, Nat.sub_zero]

theorem zero_storage_iff (hK : 0 < K) : Feasible K w 0 b ↔ w ≤ b := by
  rw [min_refill_iff hK, Nat.zero_div, Nat.sub_zero]

theorem zero_width (K S b : ℕ) : Feasible K 0 S b := by
  simp [feasible_iff]

theorem no_queries (w S b : ℕ) : Feasible 0 w S b := by
  simp [feasible_iff]

end E82.Blocks

#print axioms E82.Blocks.transcript_injective
#print axioms E82.Blocks.lower_bound
#print axioms E82.Blocks.read_prefix
#print axioms E82.Blocks.assemble_correct
#print axioms E82.Blocks.achievable
#print axioms E82.Blocks.feasible_iff
#print axioms E82.Blocks.storage_iff
#print axioms E82.Blocks.min_storage
#print axioms E82.Blocks.min_refill_iff
#print axioms E82.Blocks.min_refill
#print axioms E82.Blocks.refill_plateau
#print axioms E82.Blocks.zero_refill_iff
#print axioms E82.Blocks.zero_storage_iff
#print axioms E82.Blocks.zero_width
#print axioms E82.Blocks.no_queries
