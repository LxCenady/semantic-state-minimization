import E84Intervals
import E84LowerLimit
open Real Filter Topology Finset
noncomputable section
namespace E84
namespace Bucket

def center (w : ℕ) := bits (w.choose (w/2))

theorem center_mono : Monotone center := by
  intro w z h
  exact bits_mono ((Nat.choose_le_choose _ h).trans (Nat.choose_le_middle _ z))

lemma bounds (w : ℕ) : center w ≤ w ∧ 2^w ≤ (w+1)*2^center w := by
  have h : (w.choose (w/2)) ≤ ∑ i ∈ range (w+1), w.choose i :=
    single_le_sum (f:=fun i => w.choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h
  refine ⟨fits.mpr h,?_⟩
  have hu : ∑ i ∈ range (w+1), w.choose i ≤
      ∑ _i ∈ range (w+1), 2^center w :=
    sum_le_sum (fun i _ => (Nat.choose_le_middle i w).trans (bits_le _))
  simpa only [Nat.sum_range_choose,sum_const,card_range,smul_eq_mul,Nat.cast_id] using hu

theorem near (w : ℕ) :
    (w:ℝ)-log ((w:ℝ)+1)/log 2 ≤ center w := by
  have hh := log_le_log (show (0:ℝ)<↑(2^w:ℕ) by positivity) (Nat.cast_le.mpr (bounds w).2)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,log_pow,log_mul (by positivity) (by positivity),log_pow] at hh
  rw [sub_le_comm,le_div_iff₀ ltwo]
  linarith

def widest (n m : ℕ) := n / m + if n%m = 0 then 0 else 1

def row (n m : ℕ) (i : Fin m) := n/m + if i.val<n%m then 1 else 0

lemma row_sum (n : ℕ) {m : ℕ} (hm : 0<m) : ∑ i,row n m i=n := by
  let j := (⟨n%m,Nat.mod_lt n hm⟩ : Fin m)
  have h : univ.filter (fun i : Fin m => i.val<n%m) = Iio j := by ext i; simp [j,Fin.lt_def]
  unfold row
  rw [sum_add_distrib,sum_const,card_fin,smul_eq_mul,← card_filter,h,Fin.card_Iio]
  exact Nat.div_add_mod n m

lemma widest_bounds (n : ℕ) {m : ℕ} (hm : 0<m) :
    n≤m*widest n m ∧ m*widest n m≤n+m := by
  have h := Nat.div_add_mod n m
  have h' := Nat.mod_lt n hm
  unfold widest
  split_ifs <;> simp only [mul_add,mul_zero,mul_one] <;> omega

lemma some_wide {n m : ℕ} (hm : 0<m) (f : Fin m → ℕ) (hf : ∑ i,f i=n) :
    ∃ i,widest n m≤f i := by
  by_contra! h
  have he := sum_le_sum (s:=univ) (fun i _ => show f i+1≤widest n m from h i)
  rw [sum_add_distrib,hf,sum_const,sum_const,card_fin,smul_eq_mul,smul_eq_mul,
    mul_one] at he
  have hh := Nat.div_add_mod n m
  unfold widest at he
  split_ifs at he <;> simp only [mul_add,mul_zero,mul_one] at he <;> omega

/-- Exact minimax cost for m contiguous buckets of given lengths. Empty
buckets are allowed. Each query identifies its sole uncertain bucket. -/
theorem minimax (n b : ℕ) {m : ℕ} (hm : 0<m) :
    (∃ f : Fin m → ℕ, (∑ i,f i)=n ∧ ∀ i,∀ k ≤ f i,bits ((f i).choose k) ≤ b)
      ↔ center (widest n m) ≤ b := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨i,hi⟩ := some_wide hm f hf
    exact (center_mono hi).trans (h i (f i/2) (by omega))
  intro h
  refine ⟨row n m,row_sum n hm,fun i k _ => ?_⟩
  have hi : row n m i ≤ widest n m := by unfold row widest;split_ifs <;> omega
  exact (bits_mono (Nat.choose_le_middle k _)).trans ((center_mono hi).trans h)

theorem asymptotic : Tendsto (fun n : ℕ => (center n:ℝ)/n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono' atTop (Eventually.of_forall (fun _ => le_add_of_nonneg_right zero_le_one)) nat_inf
    have he := (log_sublinear.comp ht).mul ((nat_inf.const_div_atTop 1).const_add 1)
    rw [zero_mul] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    dsimp only [Function.comp_def]
    field_simp
  have he := (h.div_const (log 2)).const_sub 1
  rw [zero_div,sub_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hu := div_le_div_of_nonneg_right (near n) hn'.le
    rw [sub_div,div_self hn'.ne',div_right_comm] at hu
    exact hu
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by exact_mod_cast (bounds n).1)
end Bucket
end E84
