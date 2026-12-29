import PropTenModel

/-! Existence of a finite online implementation at every positive precision.
This makes the minimum in Proposition 10 an attained cost. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open SSM.Async

abbrev Grid (h : ℝ) := Fin (⌊1/h⌋₊ + 1)

def down (h x : ℝ) : Grid h :=
  ⟨min ⌊x/h⌋₊ ⌊1/h⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def point {h : ℝ} (i : Grid h) := (i.val:ℝ) * h

theorem point_unit {h : ℝ} (pos : 0 < h) (i : Grid h) : point i ∈ Set.Icc (0:ℝ) 1 := by
  have le : (i.val:ℝ) ≤ (⌊1/h⌋₊:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨mul_nonneg (Nat.cast_nonneg _) pos.le,(le_div_iff₀ pos).mp
    (le.trans (Nat.floor_le (div_nonneg zero_le_one pos.le)))⟩

theorem down_error {h x : ℝ} (pos : 0 < h) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |point (down h x) - x| ≤ h := by
  have le := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 pos.le)
  simp only [point,down,min_eq_left le,abs_le]
  constructor <;> linarith [(le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hx.1 pos.le)),
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (x/h))]

namespace Rate
variable (r : Rate) {δ : ℝ}

def rough (h : ℝ) : Machine (Fin 2 → Grid h) where
  initial _ := ⟨0,Nat.succ_pos _⟩
  step i v z j := down h (if j = i then v else r.a * point (z j))
  read z i := point (z i)

theorem rough_ok (pos : 0 < δ) :
    r.Accurate δ (r.rough ((1-r.a)*(δ/2))) := by
  let h := (1-r.a)*(δ/2)
  have hp : 0 < h := mul_pos (sub_pos.mpr r.small) (half_pos pos)
  intro w hw i
  induction w with
  | nil =>
    change |point (h:=h) ⟨0,_⟩ - 0| ≤ _
    simp [point,(half_pos pos).le]
  | cons a w ih =>
    obtain ⟨j,v⟩ := a
    obtain ⟨hv,hw⟩ := legal_cons.mp hw
    let z := (r.rough h).run w i
    rw [Code.run,value]
    change |point (down h (if i = j then v else r.a * point z)) - _| ≤ _
    by_cases e : i = j
    · rw [if_pos e,if_pos e]
      refine (down_error hp hv).trans ?_
      unfold h
      linarith [mul_pos r.pos pos]
    · rw [if_neg e,if_neg e]
      have hx := point_unit hp z
      have ha : r.a * point z ∈ Set.Icc (0:ℝ) 1 :=
        ⟨mul_nonneg r.pos.le hx.1,(mul_le_of_le_one_right r.pos.le hx.2).trans r.small.le⟩
      have old : |point z - r.value w i| ≤ δ/2 := ih hw
      have est := abs_sub_le (point (down h (r.a * point z))) (r.a * point z) (r.a * r.value w i)
      rw [← mul_sub,abs_mul,abs_of_pos r.pos] at est
      have new := down_error hp ha
      unfold h at new
      unfold h at est ⊢
      linarith [mul_le_mul_of_nonneg_left old r.pos.le]

theorem attained (pos : 0 < δ) : r.Uses δ (r.online δ) := by
  let c := r.rough ((1-r.a)*(δ/2))
  exact Nat.sInf_mem (s:={n | r.Uses δ n})
    ⟨_,_,c,r.rough_ok pos,Set.toFinite _,rfl⟩

end Rate
end
end SSM.Slice
#print axioms SSM.Slice.Rate.attained
