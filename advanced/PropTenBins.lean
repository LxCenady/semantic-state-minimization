import PropTenModel

/-! Counting the two-strip grid and attaining its cost with snapshot bins. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open Finset SSM.Async

variable {δ : ℝ}

def bins (δ x : ℝ) := ⌈x/δ⌉₊

theorem bins_pos {x : ℝ} (p : 0 < δ) (h : 0 < x) : 0 < bins δ x :=
  Nat.ceil_pos.mpr (div_pos h p)

theorem below_bins {x : ℝ} {n : ℕ} (p : 0 < δ) :
    n < bins δ x ↔ (n:ℝ)*δ < x := Nat.lt_ceil.trans (lt_div_iff₀ p)

def bin (δ x : ℝ) := bins δ x - 1

theorem bin_bound {x u : ℝ} (p : 0 < δ) (hu : 0 < u) (h : x ≤ u) :
    bin δ x < bins δ u := by
  have lo := bins_pos p hu
  have le : bins δ x ≤ bins δ u := Nat.ceil_mono (div_le_div_of_nonneg_right h p.le)
  unfold bin
  omega

theorem bin_error {x : ℝ} (p : 0 < δ) (hx : 0 ≤ x) :
    |(bin δ x:ℝ)*δ+δ/2 - x| ≤ δ/2 := by
  have l : (bin δ x:ℝ)*δ ≤ x := by
    rcases hx.eq_or_lt with e|pos
    · simp [← e,bin,bins]
    · exact ((below_bins p).mp (bin_bound p pos le_rfl)).le
  have h : bins δ x ≤ bin δ x + 1 := by unfold bin; omega
  have h' := (div_le_iff₀ p).mp (Nat.ceil_le.mp h)
  rw [Nat.cast_add,Nat.cast_one] at h'
  rw [abs_le]
  constructor <;> linarith

namespace Rate
variable (r : Rate)

def cells (δ : ℝ) :=
  range (bins δ 1) ×ˢ range (bins δ r.a) ∪ range (bins δ r.a) ×ˢ range (bins δ 1)

def snap (δ : ℝ) := 2 * bins δ 1 * bins δ r.a - (bins δ r.a)^2

theorem small_bins (p : 0 < δ) : bins δ r.a ≤ bins δ 1 :=
  Nat.ceil_mono (div_le_div_of_nonneg_right r.small.le p.le)

theorem mem_cells (p : 0 < δ) {i j : ℕ} :
    (i,j) ∈ r.cells δ ↔ i < bins δ 1 ∧ j < bins δ 1 ∧ (i < bins δ r.a ∨ j < bins δ r.a) := by
  simp only [cells,mem_union,mem_product,mem_range]
  have := r.small_bins p
  omega

theorem cells_card (p : 0 < δ) : (r.cells δ).card = r.snap δ := by
  let A := range (bins δ 1)
  let B := range (bins δ r.a)
  have eq : (A ×ˢ B) ∩ (B ×ˢ A) = B ×ˢ B := by
    ext ⟨i,j⟩
    simp only [A,B,mem_inter,mem_product,mem_range]
    have := r.small_bins p
    omega
  have h := card_union_add_card_inter (A ×ˢ B) (B ×ˢ A)
  rw [eq,card_product,card_product,card_product] at h
  unfold A B at h
  rw [card_range,card_range,mul_comm (bins δ r.a) (bins δ 1)] at h
  change (r.cells δ).card + _ = _ at h
  unfold snap
  rw [pow_two,mul_assoc]
  omega

theorem snap_pos (p : 0 < δ) : 0 < r.snap δ := by
  rw [← r.cells_card p]
  exact card_pos.mpr ⟨(0,0),(r.mem_cells p).mpr
    ⟨bins_pos p one_pos,bins_pos p one_pos,Or.inl (bins_pos p r.pos)⟩⟩

def pair (w : Word) (δ : ℝ) := (bin δ (r.value w 0),bin δ (r.value w 1))

theorem pair_mem (p : 0 < δ) (w : Word) (hw : Safe w) : r.pair w δ ∈ r.cells δ := by
  obtain ⟨hx,hy,h⟩ := r.reachable w hw
  exact (r.mem_cells p).mpr ⟨bin_bound p one_pos hx.2,bin_bound p one_pos hy.2,
    h.imp (bin_bound p r.pos) (bin_bound p r.pos)⟩

theorem snapshot_upper (p : 0 < δ) :
    ∃ (encode : Word → r.cells δ) (read : r.cells δ → Fin 2 → ℝ),
      r.Snapshot δ encode read := by
  let encode (w : Word) : r.cells δ :=
    if hw : Safe w then ⟨_,r.pair_mem p w hw⟩
    else ⟨(0,0),(r.mem_cells p).mpr ⟨bins_pos p one_pos,bins_pos p one_pos,
      Or.inl (bins_pos p r.pos)⟩⟩
  let read (s : r.cells δ) (i : Fin 2) :=
    ((if i = 0 then s.val.1 else s.val.2):ℝ) * δ + δ/2
  refine ⟨encode,read,?_⟩
  intro w hw i
  have e := bin_error p (r.unit w hw i).1
  fin_cases i <;> simpa [encode,read,hw,pair] using e

end Rate
end
end SSM.Slice
#print axioms SSM.Slice.Rate.cells_card
#print axioms SSM.Slice.Rate.snapshot_upper
