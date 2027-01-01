import Profile
noncomputable section
open Real Filter Topology
namespace FDBlock.Letter
variable {b n l r : ℕ}
def size (g : Gate b) (l n : ℕ) := Fintype.card (World g n l)
def amount (g : Gate b) (l n : ℕ) :=
  gap (@step b n l g) see (2^b)
def slope (b l : ℕ) : ℝ := 2 * b * l * log 2
def ballast (g : Gate b) := Fintype.card (Witness g ⊕ Dummy b)

lemma slope_pos (hb : 0 < b) (hl : 0 < l) : 0 < slope b l :=
  mul_pos (by positivity) (log_pos (by norm_num))

lemma root_size (b n l : ℕ) :
    log (Fintype.card (Root b n l)) = (n + (1 : ℝ)) * slope b l := by
  simp only [Root,Pos,Word,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,log_pow]
  rw [log_mul (by positivity) (by positivity),log_pow]
  unfold slope
  ring

lemma size_bound (g : Gate b) (l n : ℕ) :
    (n + (1 : ℝ)) * slope b l ≤ log (size g l n) ∧
    log (size g l n) ≤ (n + (1 : ℝ)) * slope b l + log (1 + (ballast g : ℝ)) := by
  rw [← root_size]
  have he : size g l n = Fintype.card (Root b n l) + ballast g := Fintype.card_sum
  rw [he,Nat.cast_add,← log_mul (by positivity) (by positivity)]
  have h : (1 : ℝ) ≤ Fintype.card (Root b n l) := by
    exact_mod_cast (Fintype.card_pos (α := Root b n l))
  exact ⟨log_le_log (by positivity) (le_add_of_nonneg_right (by positivity)),
    log_le_log (by positivity) (by linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (ballast g))])⟩

lemma grows (g : Gate b) (hb : 0 < b) (hl : 0 < l) : Tendsto (size g l) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  have hh : 2^(n+1) ≤ Fintype.card (Root b n l) := by
    simp only [Root,Word,Pos,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have h2 : 2 ≤ (2^b : ℕ) := le_self_pow₀ (by decide) hb.ne'
    apply le_trans (pow_le_pow_left' (h2.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^b))) _)
    exact Nat.pow_le_pow_right (by positivity) (Nat.le_mul_of_pos_right _ hl)
  have he : size g l n = Fintype.card (Root b n l) + ballast g := Fintype.card_sum
  have ht : n < 2^n := Nat.lt_two_pow_self
  rw [pow_succ] at hh
  dsimp only
  omega

def reward (g : Gate b) (l : ℕ) : ℝ := l * gain g * log 2 / 4

lemma amount_lower (g : Gate b) (l n : ℕ) :
    (n + (1 : ℝ)) * reward g l - n * (b * log 2) - log (Fintype.card (Hist g)) ≤
      amount g l n := by
  unfold amount gap
  apply sub_le_sub _ (h_le (history g n l))
  apply le_csInf (fixed_nonempty _ _ (by positivity))
  rintro _ ⟨m,hm,S,_,z,p,h,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  unfold reward
  linarith [canonical_lower h]

lemma one_family (g : Gate b) (hb : 0 < b) (hl : 0 < l) (hr : excess g ≤ r) :
    limsup (fun n => amount g l n / log (size g l n)) atTop ∈ values (2^b) r := by
  refine ⟨Act b l,Out b,inferInstance,inferInstance,size g l,amount g l,grows g hb hl,?_,rfl⟩
  intro n
  refine ⟨Out b,inferInstance,le_rfl,?_⟩
  exact ⟨World g n l,inferInstance,inferInstance,step,see,Hist g,inferInstance,histRead,holds,
    onto,history g n l,(history_size g).le.trans (Nat.add_le_add_left hr _),rfl,rfl⟩

lemma per_family (g : Gate b) (hb : 0 < b) (hl : 0 < l) :
    gain g / (8 * b) - 1 / (2 * l) ≤
      limsup (fun n => amount g l n / log (size g l n)) atTop := by
  have hs := slope_pos hb hl
  have hp (n) : 0 < log (size g l n) := lt_of_lt_of_le (by positivity) (size_bound g l n).1
  have hq : 0 < 2^b := by positivity
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => amount g l n / log (size g l n)) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards with n
    exact (div_le_one (hp n)).mpr (((basic (@step b n l g) see hq).2).trans (full _ _ hq))
  apply le_limsup_of_le hu
  intro y hy
  obtain ⟨j,hj⟩ := hy.exists
  have hy0 : 0 ≤ y := le_trans (div_nonneg (basic (@step b j l g) see hq).1 (hp j).le) hj
  let c := y * (slope b l + log (1 + (ballast g : ℝ))) +
    log (Fintype.card (Hist g)) - reward g l
  have hh : reward g l - b * log 2 - y * slope b l ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hy,eventually_gt_atTop 0] with n hn hn0
    rw [le_div_iff₀ (by positivity)]
    unfold c
    have ht := (amount_lower g l n).trans (((div_le_iff₀ (hp n)).mp hn).trans
      (mul_le_mul_of_nonneg_left (size_bound g l n).2 hy0))
    linarith
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = reward g l - b * log 2 := by unfold reward slope; field_simp; ring
    _ ≤ _ := by linarith

theorem gamma_lower (g : Gate b) (hb : 0 < b) (hr : excess g ≤ r) :
    gain g / (8 * b) ≤ Gamma b r := by
  have hq : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  have hbdd : BddAbove (values (2^b) r) := ⟨_,fun _ ha => value_upper hq ha⟩
  have ht : Tendsto (fun l : ℕ => 1 / (2 * (l : ℝ))) atTop (𝓝 0) := by
    simp_rw [← div_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := gain g / (8 * b))).sub ht
  rw [sub_zero] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (per_family g hb hl).trans (le_csSup hbdd (one_family g hb hl hr))

#print axioms gamma_lower
end FDBlock.Letter
