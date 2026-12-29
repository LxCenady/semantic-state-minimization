import FiveRewardsCycles
import TwoScaleOptimal
import ProjectedBits

/-! Example 3 with the actual integer bit budget of the strict online
minimum and K equal to the integer square root of the horizon. -/
namespace SSM.FiveRewards
noncomputable section
open SSM.CycleDefect SSM.Exposed Real

def system : System Q Bool (Fin 5) where
  step := step
  o := initial
  weight := reward
  connected p q := ⟨route p q,(SSM.VectorDefect.run_fold step p _).trans (route_ok p q)⟩

theorem system_total (p : Q) (v : Word) (i : Fin 5) :
    system.total p v i = (value p v i : ℤ) := by
  induction v generalizing p with
  | nil => rfl
  | cons a v ih =>
    change reward p a i + system.total (step p a) v i = _
    rw [ih,value,Pi.add_apply,Int.natCast_add]
    rfl

theorem overlap_occurs (u v : Word) (hu : 0 < u.length) :
    overlap u v = occurs u v := by
  induction v using List.reverseRecOn with
  | nil =>
    have no : ¬ u <:+ [] := fun h => (not_lt_of_ge h.length_le) hu
    simp [overlap,endpoints,endsWith,occurs,no]
  | append_singleton v a ih =>
    rw [occurs_snoc hu,← ih,overlap,endpoints_push]
    by_cases h : u <:+ v++[a] <;> simp [endsWith,h,overlap]

theorem supplied {K : ℕ} (hk : 3 ≤ K) (v : Word) :
    total v 0 = hist K v [true] ∧ total v 1 = hist K v [true,true] ∧
    total v 2 = hist K v [true,false,true] := by
  have count (x : Word) : x.count true = occurs [true] x := by
    induction x with
    | nil => rfl
    | cons a v ih =>
      cases a <;> simp [occurs,List.prefix_iff_eq_take,ih,List.count_cons,Nat.add_comm]
  obtain ⟨h0,h1,h2,_⟩ := short_rewards v
  rw [h0,count,h1,h2,overlap_occurs _ _ (by decide),overlap_occurs _ _ (by decide)]
  simp [hist,hk,show 2 ≤ K by omega,show 1 ≤ K by omega]

theorem sqrt_scale {N k : ℕ} (hk : 0 < k) (h : k = N.sqrt) :
    (N:ℝ)*k ≤ TwoScale.realScale 1 1 N k ∧
    TwoScale.realScale 1 1 N k ≤ 10*((N:ℝ)*k) := by
  have lo : k*k ≤ N := h.symm ▸ Nat.sqrt_le N
  have hi : N < (k+1)*(k+1) := h.symm ▸ Nat.lt_succ_sqrt N
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kn : k ≤ N := h.symm ▸ Nat.sqrt_le_self N
  have h2 : (1:ℝ) ≤ N := by exact_mod_cast hk.trans_le kn
  have pos : (0:ℝ) < k := by positivity
  have divlo : (k:ℝ) ≤ (N:ℝ)/k := (le_div_iff₀ pos).mpr (by exact_mod_cast lo)
  have divhi : (N:ℝ)/k ≤ 4*k := by
    apply (div_le_iff₀ pos).mpr
    have e : (N:ℝ) < (k+1:ℝ)*(k+1) := by exact_mod_cast hi
    nlinarith
  simp only [TwoScale.realScale,pow_one]
  constructor
  · exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · calc
      _ ≤ (2*(N:ℝ))*(5*k) := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring

theorem sqrt_log {N k : ℕ} (hk : 0 < k) (h : k = N.sqrt) :
    2*log k ≤ log N ∧ log N ≤ 2 * (log 2 + log k) := by
  have lo : k*k ≤ N := h.symm ▸ Nat.sqrt_le N
  have hi : N < (k+1)*(k+1) := h.symm ▸ Nat.lt_succ_sqrt N
  have upper : N ≤ (2*k)*(2*k) :=
    hi.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have pos : 0 < N := Nat.lt_of_lt_of_le (Nat.mul_pos hk hk) lo
  have x := log_le_log (by positivity : (0:ℝ) < (k:ℝ)*k)
    (show (k:ℝ)*k ≤ N by exact_mod_cast lo)
  have y := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ (2*k:ℝ)*(2*k) by exact_mod_cast upper)
  rw [log_mul (by positivity) (by positivity)] at x
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at y
  constructor <;> linarith

theorem bit_error {N k m : ℕ} (hk : 0 < k) (kn : k = N.sqrt) (hm : 0 < m)
    {U D : ℝ} (hu : 0 < U) (hd : 0 < D)
    (up : (m:ℝ) ≤ U * TwoScale.realScale 1 1 N k)
    (down : TwoScale.realScale 1 1 N k ≤ D * (m:ℝ)) :
    |(Nat.clog 2 m : ℝ) - 3/2 * (log N / log 2)| ≤
      2 + (|log (U*10)| + |log D|) / log 2 := by
  have hn : 0 < N := hk.trans_le (kn.symm ▸ Nat.sqrt_le_self N)
  obtain ⟨x,y⟩ := sqrt_scale hk kn
  obtain ⟨l,r⟩ := sqrt_log hk kn
  have hi : (m:ℝ) ≤ (U*10)*((N:ℝ)*k) := by
    rw [mul_assoc]
    exact up.trans (mul_le_mul_of_nonneg_left y hu.le)
  have h1 := log_le_log (by positivity : (0:ℝ) < m) hi
  have h2 := log_le_log (by positivity : (0:ℝ) < (N:ℝ)*k) (x.trans down)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity : (N:ℝ) ≠ 0)
    (by positivity)] at h1
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h2
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  have h3 := SSM.Digits.rounding_bit hm
  rw [abs_lt] at h3
  obtain ⟨h3,h4⟩ := h3
  have h5 := mul_lt_mul_of_pos_right h3 two
  have h6 := mul_lt_mul_of_pos_right h4 two
  rw [sub_mul,div_mul_cancel₀ _ two.ne'] at h5 h6
  apply le_of_mul_le_mul_right _ two
  rw [← mul_div_assoc,add_mul,div_mul_cancel₀ _ two.ne']
  conv_lhs => rhs; rw [← abs_of_pos two]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ two.ne',abs_le]
  constructor <;> linarith [le_abs_self (log D),abs_nonneg (log (U*10)),
    le_abs_self (log (U*10)),abs_nonneg (log D)]

def bits (N : ℕ) := Nat.clog 2 (TwoScale.strictMin system N.sqrt N)

theorem least_bits {N : ℕ} (hn : 1 ≤ N) :
    IsLeast {k : ℕ | ∃ m ∈ TwoScale.strictCosts system N.sqrt N, m ≤ 2^k} (bits N) := by
  have pos : 0 < N.sqrt := Nat.le_sqrt.mpr hn
  have h := (TwoScale.least system N.sqrt N pos).1
  refine ⟨⟨_,h.1,Nat.le_pow_clog (by decide : 1 < 2) _⟩,?_⟩
  rintro k ⟨m,hm,he⟩
  exact (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp ((h.2 hm).trans he)

theorem example_bits :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
      |(bits N : ℝ) - 3/2 * (log N / log 2)| ≤ C := by
  obtain ⟨W,U,D,_,hu,hd,H⟩ := TwoScale.optimal system potential normal
  refine ⟨2 + (|log (U*10)| + |log D|) / log 2, max W 3 * max W 3,?_,?_⟩
  · have : 0 < log 2 := Real.log_pos (by norm_num)
    positivity
  intro N hn
  obtain ⟨hw,hk⟩ := max_le_iff.mp (Nat.le_sqrt.mpr hn)
  have pos : 0 < N.sqrt := by omega
  have fit := (Nat.mul_le_mul_right N.sqrt hw).trans (Nat.sqrt_le N)
  obtain ⟨up,down⟩ := H N.sqrt N pos (Or.inr fit)
  have eq₁ : TwoScale.h system = 1 := hard_rank
  have eq₂ : TwoScale.r system potential N.sqrt = 2 := by
    change r N.sqrt = 2
    have e := congrArg Prod.snd (example_three N.sqrt pos)
    simpa [show N.sqrt ≠ 1 by omega,show N.sqrt ≠ 2 by omega] using e
  rw [eq₁,eq₂,show 2-1 = (1:ℕ) by decide] at up down
  obtain ⟨po,le⟩ := (TwoScale.least system N.sqrt N pos).2.2
  exact bit_error pos rfl (po.trans_le le) hu hd up down

end
end SSM.FiveRewards
#print axioms SSM.FiveRewards.system_total
#print axioms SSM.FiveRewards.supplied
#print axioms SSM.FiveRewards.least_bits
#print axioms SSM.FiveRewards.example_bits
#print axioms SSM.FiveRewards.bit_error
