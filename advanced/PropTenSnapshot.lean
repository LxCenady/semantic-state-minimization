import PropTenBins
import PropTenFinite

/-! A single common grid, with spacing strictly greater than Δ, packs
both strips by points that each occur after exactly two writes. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open SSM.Async
variable {δ t : ℝ}

theorem pitch (p : 0 < δ) {u : ℝ} (hu : 0 < u) :
    ∃ t : ℝ, δ < t ∧ ∀ i : ℕ, i < bins δ u → (i:ℝ) * t ≤ u := by
  let n := bins δ u - 1
  have hn : n < bins δ u := by have := bins_pos p hu; unfold n; omega
  by_cases h : n = 0
  · refine ⟨δ+1,by linarith,?_⟩
    intro i hi
    have : i = 0 := by unfold n at h; omega
    simpa [this] using hu.le
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  refine ⟨u/n,(lt_div_iff₀ hp).mpr (by linarith [(below_bins p).mp hn]),?_⟩
  intro i hi
  have le : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by unfold n; omega)
  exact (mul_le_mul_of_nonneg_right le (div_pos hu hp).le).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem separated_digits {x y : ℕ} {a : ℝ} (lt : δ < t) (p : 0 < δ)
    (hx : |a - x * t| ≤ δ/2) (hy : |a - y * t| ≤ δ/2) : x = y := by
  have le (i j : ℕ) (hi : |a - i*t| ≤ δ/2) (hj : |a - j*t| ≤ δ/2) : j ≤ i := by
    by_contra! gt
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast gt
    linarith [abs_le.mp hi,abs_le.mp hj,mul_le_mul_of_nonneg_right h (p.trans lt).le]
  exact le_antisymm (le _ _ hy hx) (le _ _ hx hy)

namespace Rate
variable (r : Rate)

theorem packing (p : 0 < δ) :
    ∃ (t : ℝ) (w : r.cells δ → Word), δ < t ∧ ∀ z, Safe (w z) ∧ (w z).length = 2 ∧
      r.value (w z) 0 = z.val.1 * t ∧ r.value (w z) 1 = z.val.2 * t := by
  obtain ⟨a,ha,h1⟩ := pitch p one_pos
  obtain ⟨b,hb,h2⟩ := pitch p r.pos
  let t := min a b
  have gt : δ < t := lt_min ha hb
  have one (i : ℕ) (h : i < bins δ 1) : (i:ℝ)*t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (p.trans gt).le,
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans (h1 i h)⟩
  have small (i : ℕ) (h : i < bins δ r.a) : (i:ℝ)*t ≤ r.a :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans (h2 i h)
  have hit (z : r.cells δ) : r.region (z.val.1*t) (z.val.2*t) := by
    obtain ⟨x,y,h⟩ := (r.mem_cells p).mp z.property
    exact ⟨one _ x,one _ y,h.imp (small _) (small _)⟩
  choose w hw using fun z => r.realize (hit z)
  exact ⟨t,w,gt,hw⟩

theorem snapshot_lower {S : Type} [Fintype S] (p : 0 < δ) (encode : Word → S)
    (read : S → ℕ → Fin 2 → ℝ)
    (ok : ∀ w, Safe w → ∀ i, |read (encode w) w.length i - r.value w i| ≤ δ/2) :
    r.snap δ ≤ Fintype.card S := by
  obtain ⟨t,w,gt,h⟩ := r.packing p
  rw [← r.cells_card p,← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun z => encode (w z))
  intro z y e
  change encode (w z) = encode (w y) at e
  obtain ⟨hz,lz,xz,yz⟩ := h z
  obtain ⟨hy,ly,xy,yy⟩ := h y
  have a := ok _ hz 0
  have b := ok _ hy 0
  have c := ok _ hz 1
  have d := ok _ hy 1
  rw [lz,xz,e] at a
  rw [ly,xy] at b
  rw [lz,yz,e] at c
  rw [ly,yy] at d
  exact Subtype.ext (Prod.ext (separated_digits gt p a b) (separated_digits gt p c d))

theorem snap_le_online (p : 0 < δ) : r.snap δ ≤ r.online δ := by
  obtain ⟨S,c,ok,fin,e⟩ := r.attained p
  letI := fin.fintype
  let f (w : Word) : c.reached inputs :=
    if hw : Safe w then ⟨c.run w,w,hw,rfl⟩ else c.start inputs
  rw [← e,Nat.card_eq_fintype_card]
  refine r.snapshot_lower p f (fun s _ => c.read s.val) ?_
  intro w hw i
  simpa [f,hw] using ok w hw i

end Rate
end
end SSM.Slice
#print axioms SSM.Slice.Rate.snapshot_lower
#print axioms SSM.Slice.Rate.snap_le_online
