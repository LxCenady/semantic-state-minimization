import E84Kappa
/-! Verified integer enclosure of D · ln(a/b). The evaluator reduces only
natural numbers. The real bounds use the Taylor remainder at |z| ≤ 1/2. -/
open Finset Real
noncomputable section
namespace E84.Cert

def D : ℕ := 1000000000000
lemma D_pos : (0:ℝ)<D := by norm_num [D]
lemma Dn : 0<D := by decide

def series (a b n : ℕ) := Nat.rec (motive:=fun _ => ℕ) 0
  (fun i acc => acc + D*a^(i+1)/(b^(i+1)*(i+1))) n
lemma succ (a b i : ℕ) : series a b (i+1) = series a b i + D*a^(i+1)/(b^(i+1)*(i+1)) := rfl

lemma round_nat (u v : ℕ) (hv : 0 < v) :
    (↑(u/v) : ℝ) ≤ (u:ℝ)/v ∧ (u:ℝ)/v ≤ (↑(u/v):ℝ) + 1 := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  constructor
  · rw [le_div_iff₀ hv']
    exact_mod_cast Nat.div_mul_le_self u v
  · rw [div_le_iff₀ hv',mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ u hv).le

lemma series_bounds (a b : ℕ) (hb : 0 < b) (n : ℕ) :
    let v := (D:ℝ) * (∑ i ∈ range n, ((a:ℝ)/b)^(i+1)/((i:ℝ)+1))
    (series a b n:ℝ) ≤ v ∧ v ≤ (series a b n:ℝ)+n := by
  dsimp only
  induction n with
  | zero => simp [series]
  | succ i ih =>
    have h := round_nat (D*a^(i+1)) (b^(i+1)*(i+1)) (by positivity)
    have he : (D:ℝ) * (((a:ℝ)/b)^(i+1)/((i:ℝ)+1)) =
        (↑(D*a^(i+1)):ℝ)/(↑(b^(i+1)*(i+1)):ℝ) := by
      push_cast
      rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_div]
    rw [succ,Nat.cast_add,sum_range_succ,mul_add (D:ℝ),he,Nat.cast_succ]
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

lemma tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (D:ℝ) * |(∑ i ∈ range 40, x^(i+1)/((i:ℝ)+1)) + log (1-x)| ≤ 1 := by
  have h := abs_log_sub_add_sum_range_le (x:=x) (by rw [abs_of_nonneg hx]; linarith) 40
  rw [abs_of_nonneg hx] at h
  refine (mul_le_mul_of_nonneg_left h D_pos.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1 - x)]
  have e := pow_le_pow_left₀ hx hu 41
  norm_num [D] at e ⊢
  linarith

def lo (a b : ℕ) := series (a-b) a 40 - 1
def hi (a b : ℕ) := series (a-b) a 40 + 41

lemma near {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) (h : a ≤ 2*b) :
    (lo a b:ℝ) ≤ (D:ℝ)*log ((a:ℝ)/b) ∧ (D:ℝ)*log ((a:ℝ)/b) ≤ (hi a b:ℝ) := by
  have ha := hb.trans_le hab
  let x := ((a-b:ℕ):ℝ)/a
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1/2 := by
    rw [show x = ((a:ℝ)-b)/a by simp [x,hab],div_le_iff₀ ha']
    have : (a:ℝ) ≤ 2*b := by exact_mod_cast h
    linarith
  have he : 1-x = (b:ℝ)/a := by
    unfold x
    rw [Nat.cast_sub hab,sub_div,div_self ha'.ne']
    ring
  have hl := tail hx hu
  rw [he,log_div hb'.ne' ha'.ne',← abs_of_pos D_pos, ← abs_mul,abs_le] at hl
  have hs := series_bounds (a-b) a ha 40
  dsimp only at hs
  norm_num only [Nat.cast_ofNat] at hs
  rw [log_div ha'.ne' hb'.ne']
  constructor
  · by_cases hs1 : 1 ≤ series (a-b) a 40
    · rw [lo,Nat.cast_sub hs1,Nat.cast_one]
      linarith only [hl.2,hs.1]
    · simp only [lo,Nat.sub_eq_zero_of_le (le_of_not_ge hs1),Nat.cast_zero]
      exact mul_nonneg D_pos.le (sub_nonneg.mpr (log_le_log hb' (show (b:ℝ)≤a by exact_mod_cast hab)))
  · rw [hi,Nat.cast_add,Nat.cast_ofNat]
    linarith only [hl.1,hs.2]

def shift (a b : ℕ) := Nat.rec (motive:=fun _ => ℕ) 0
  (fun i d => if 2^(i+1)*b ≤ a then i+1 else d) 65

def ok (a b d : ℕ) := decide (2^d*b ≤ a ∧ a ≤ 2*(2^d*b))
def down (a b : ℕ) :=
  let d := shift a b
  if ok a b d then d*lo 2 1 + lo a (2^d*b) else 0
def up (a b : ℕ) :=
  let d := shift a b
  if ok a b d then d*hi 2 1 + hi a (2^d*b) else D*a

theorem bound {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    (down a b:ℝ) ≤ (D:ℝ)*log ((a:ℝ)/b) ∧ (D:ℝ)*log ((a:ℝ)/b) ≤ (up a b:ℝ) := by
  let d := shift a b
  by_cases ho : ok a b d = true
  case neg =>
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have ha' : (b:ℝ) ≤ a := by exact_mod_cast hab
    have hv : 0 < (b:ℝ) := by linarith
    have hd := div_pos (hv.trans_le ha') hv
    simp only [down,up,show ¬ok a b (shift a b) = true from ho,Bool.false_eq_true,if_false,Nat.cast_zero,Nat.cast_mul]
    exact ⟨mul_nonneg D_pos.le (log_nonneg ((one_le_div hv).mpr ha')),
      mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hd).trans
        ((sub_le_self _ zero_le_one).trans (div_le_self (by linarith) hb'))) D_pos.le⟩
  obtain ⟨h1,h2⟩ := of_decide_eq_true (show decide (2^d*b ≤ a ∧ a ≤ 2*(2^d*b)) = true from ho)
  have h3 : 0 < 2^d*b := by positivity
  have h4 := near h3 h1 h2
  have h5 := near (b:=1) (a:=2) (by decide) (by decide) (by decide)
  simp only [Nat.cast_one,Nat.cast_ofNat,div_one] at h5
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have ha' : (0:ℝ)<a := by exact_mod_cast (hb.trans_le hab)
  rw [log_div ha'.ne' (by exact_mod_cast h3.ne'),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by positivity) hb'.ne',log_pow] at h4
  simp only [down,up,show ok a b (shift a b) = true from ho,if_true]
  rw [log_div ha'.ne' hb'.ne',Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  change (d:ℝ) * lo 2 1 + (lo a (2^d * b):ℝ) ≤ _ ∧ _ ≤ (d:ℝ) * hi 2 1 + (hi a (2^d * b):ℝ)
  constructor
  · linarith only [h4.1,mul_le_mul_of_nonneg_left h5.1 (Nat.cast_nonneg d)]
  · linarith only [h4.2,mul_le_mul_of_nonneg_left h5.2 (Nat.cast_nonneg d)]

lemma bound_two : (down 2 1:ℝ) ≤ (D:ℝ)*log 2 ∧ (D:ℝ)*log 2 ≤ (up 2 1:ℝ) := by
  simpa using bound (b:=1) (a:=2) (by decide) (by decide)

lemma down_two : 0 < down 2 1 := by decide +kernel
end E84.Cert
