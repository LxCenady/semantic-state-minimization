import PropTenLines

/-! The explicit positive excess in the online lower bound at every scale. -/
namespace SSM.Slice.Rate
noncomputable section
open scoped Classical
variable (r : Rate) {δ u : ℝ} {k : ℕ}

def base := 2*r.a - r.a^2

def factor (k : ℕ) (u : ℝ) := min (r.a/u) ((1-r.a)/(k*(1-u)))

def excess (k : ℕ) (u : ℝ) := r.a*u*(1-u)*r.factor k u

theorem base_pos : 0 < r.base := by
  unfold base
  nlinarith [r.pos,r.small]

theorem factor_pos (hk : 0 < k) (hu : 0 < u) (lt : u < 1) : 0 < r.factor k u :=
  lt_min (div_pos r.pos hu)
    (div_pos (sub_pos.mpr r.small) (mul_pos (by exact_mod_cast hk) (sub_pos.mpr lt)))

theorem excess_pos (hk : 0 < k) (hu : 0 < u) (lt : u < 1) : 0 < r.excess k u :=
  mul_pos (mul_pos (mul_pos r.pos hu) (sub_pos.mpr lt)) (r.factor_pos hk hu lt)

theorem split_rate (h : ¬ ∃ b : ℕ, 1/r.a = b) :
    ∃ (k : ℕ) (u : ℝ), 0 < k ∧ 0 < u ∧ u < 1 ∧ 1/r.a = k+u := by
  let k := ⌊1/r.a⌋₊
  have inv : 1 < 1/r.a := (lt_div_iff₀ r.pos).mpr (by simpa using r.small)
  have lo : (k:ℝ) < 1/r.a := lt_of_le_of_ne (Nat.floor_le (div_pos one_pos r.pos).le)
    (fun e => h ⟨k,e.symm⟩)
  have hi : 1/r.a < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,1/r.a-k,?_,sub_pos.mpr lo,by linarith,by ring⟩
  exact Nat.floor_pos.mpr inv.le

theorem line_bound {N Q T : ℕ} (pos : 0 < δ) (hk : 0 < k) (hu : 0 < u) (lt : u < 1)
    (eq : 1/r.a = k+u) (h : r.Lines δ u k N Q T) :
    r.base + r.excess k u ≤ N*δ^2 := by
  obtain ⟨l,m,total,weighted⟩ := h
  let x := Q*δ-1
  let y := T*δ-r.a
  let c := r.factor k u
  have hx : 0 ≤ x := sub_nonneg.mpr l
  have hy : 0 ≤ y := sub_nonneg.mpr m
  have hp : 0 < (k:ℝ)*(1-u) := mul_pos (by exact_mod_cast hk) (sub_pos.mpr lt)
  have l1 : c*u ≤ r.a := (le_div_iff₀ hu).mp (min_le_left _ _)
  have l2 : c*((k:ℝ)*(1-u)) ≤ 1-r.a := (le_div_iff₀ hp).mp (min_le_right _ _)
  have prod := (div_eq_iff r.pos.ne').mp eq
  have needed : r.a*u*(1-u) ≤ u*x+k*(1-u)*y := by
    unfold x y
    linarith [congrArg (fun w : ℝ => (1-u)*w) prod]
  have gap : r.excess k u ≤ r.a*x+(1-r.a)*y := by
    have hc : 0 ≤ c := (r.factor_pos hk hu lt).le
    change r.a*u*(1-u)*c ≤ _
    linarith [mul_le_mul_of_nonneg_left needed hc,mul_le_mul_of_nonneg_right l1 hx,
      mul_le_mul_of_nonneg_right l2 hy]
  unfold x y at gap
  unfold base
  linarith [mul_le_mul_of_nonneg_right total pos.le]

theorem online_bound (pos : 0 < δ) (hk : 0 < k) (hu : 0 < u) (lt : u < 1)
    (eq : 1/r.a = k+u) :
    r.base + r.excess k u ≤ (r.online δ:ℝ)*δ^2 := by
  obtain ⟨_,_,h⟩ := r.optimal_lines pos hu lt eq
  exact r.line_bound pos hk hu lt eq h

end
end SSM.Slice.Rate
#print axioms SSM.Slice.Rate.online_bound
