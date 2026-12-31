import Blocks

/-!
One selector-dependent read in a requested bank. The cache is computed
once, before the bank is chosen. The sender gets the bank index, cache,
selector and the single w-bit page at that selector. The receiver gets
only the bank index, cache and fixed-width reply. In particular the
selector is not sent as free side information. No independence between
cache entries is imposed; every database and every query must work.
-/

namespace E82.Active
open E82.Blocks

abbrev DB (K n w : ℕ) := Fin K → Fin n × (Fin n → Bits w)

variable {K n w S b : ℕ}

def selected (x : DB K n w) : Body K w := fun i => (x i).2 (x i).1

/-- The sender sees the contents of exactly the selected page, with no
argument for any other page or bank. -/
def Feasible (K n w S b : ℕ) : Prop :=
  ∃ (install : DB K n w → Bits S)
    (send : Bits S → Fin K → Fin n → Bits w → Bits b)
    (out : Bits S → Fin K → Bits b → Bits w),
    ∀ x i, out (install x) i (send (install x) i (x i).1 (selected x i)) = selected x i

/-- Restrict to selector zero and fill the other pages with zeros. -/
def embed (hn : 0 < n) (y : Body K w) : DB K n w := fun i =>
  (⟨0, hn⟩, fun j => if j.val = 0 then y i else fun _ => false)

theorem selected_embed (hn : 0 < n) (y : Body K w) : selected (embed hn y) = y := by
  funext i
  simp [selected, embed]

/-- A bank protocol would also solve arbitrary independent block requests. -/
theorem to_blocks (hn : 0 < n) (h : Feasible K n w S b) : Blocks.Feasible K w S b := by
  obtain ⟨install, send, out, ok⟩ := h
  refine ⟨fun y => install (embed hn y),
    fun y i => send (install (embed hn y)) i (embed hn y i).1 (y i), out, ?_⟩
  intro y i
  simpa only [selected_embed] using ok (embed hn y) i

/-- The response is local to just one received page. -/
def pageSuffix (b : ℕ) (v : Bits w) : Bits b := fun j =>
  if hj : w - b + j.val < w then v ⟨w - b + j.val, hj⟩ else false

theorem pageSuffix_eq (b : ℕ) (x : DB K n w) (i : Fin K) :
    pageSuffix b (selected x i) = Blocks.suffixSend b (selected x) i := rfl

/-- Store the prefixes of the selected values. After the query, a local
suffix of the single selected page completes the answer. -/
theorem achievable (fits : K * (w - b) ≤ S) : Feasible K n w S b := by
  refine ⟨fun x => prefixStore S b (selected x),
    fun _ _ _ v => pageSuffix b v, assemble fits, ?_⟩
  intro x i
  dsimp only
  rw [pageSuffix_eq]
  exact assemble_correct fits (selected x) i

theorem feasible_iff (hn : 0 < n) : Feasible K n w S b ↔ K * (w - b) ≤ S :=
  ⟨fun h => Blocks.storage_iff.mp (to_blocks hn h), achievable⟩

theorem blocks_iff (hn : 0 < n) : Feasible K n w S b ↔ Blocks.Feasible K w S b :=
  (feasible_iff hn).trans Blocks.storage_iff.symm

theorem min_storage (K w b : ℕ) (hn : 0 < n) :
    IsLeast {S | Feasible K n w S b} (K * (w - b)) :=
  ⟨achievable le_rfl, fun _ h => (feasible_iff hn).mp h⟩

theorem min_refill (w S : ℕ) (hK : 0 < K) (hn : 0 < n) :
    IsLeast {b | Feasible K n w S b} (w - S / K) := by
  simp only [blocks_iff hn]
  exact Blocks.min_refill w S hK

end E82.Active

#print axioms E82.Active.selected_embed
#print axioms E82.Active.to_blocks
#print axioms E82.Active.pageSuffix_eq
#print axioms E82.Active.achievable
#print axioms E82.Active.feasible_iff
#print axioms E82.Active.blocks_iff
#print axioms E82.Active.min_storage
#print axioms E82.Active.min_refill
