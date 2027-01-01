import Tensor

/-! Theorem B, including the optimum over all tables and its root limit. -/
noncomputable section
open Finset Real Filter Topology
namespace FDBlock.Cube
abbrev Face (m : ℕ) := Fin m → Option Bool
abbrev Vertex (m : ℕ) := Fin m → Bool
def side : Option Bool → Finset Bool
  | none => univ
  | some b => {b}
def inc (b : Bool) (s : Option Bool) := b ∈ side s
def weight (b c : Bool) : ℝ := if b = c then 1 else 1/2
def opp : Option Bool → Bool → Bool
  | none, b => !b
  | some _, b => b

variable {m : ℕ}
def Legal (p : Face m → Vertex m) := ∀ f k, p f k ∈ side (f k)
def load (p : Face m → Vertex m) := univ.sup fun v => (outputs p (together inc) v).card
lemma exists_load (m : ℕ) : ∃ n : ℕ, ∃ p : Face m → Vertex m, Legal p ∧ load p = n := by
  let p (f : Face m) (k) := (f k).getD false
  refine ⟨_,p,?_,rfl⟩
  intro f k
  unfold p
  cases f k <;> simp [side]

open Classical in
def D (m : ℕ) : ℕ := Nat.find (exists_load m)

lemma optimal (m : ℕ) : (∃ p : Face m → Vertex m, Legal p ∧ load p = D m) ∧
    ∀ p : Face m → Vertex m, Legal p → D m ≤ load p := by
  classical exact ⟨Nat.find_spec (exists_load m), fun p hp =>
    Nat.find_min' (exists_load m) ⟨p,hp,rfl⟩⟩

lemma vertices {p : Face m → Vertex m} (hp : Legal p) :
    3^m ≤ 2^m * load p := by
  let v (f : Face m) (k) := opp (f k) (p f k)
  let U (x : Vertex m) := outputs p (together inc) x
  have hv (f) : p f ∈ U (v f) := by
    refine output_mem.mpr ⟨f,fun k => ?_,rfl⟩
    unfold v inc
    have h := hp f k
    cases he : f k <;> simp_all [opp, side]
  let pair (f) : (Σ x : Vertex m, ↥(U x)) := ⟨v f, p f, hv f⟩
  have hi : Function.Injective pair := by
    intro f g hfg
    have h1 : v f = v g := congrArg Sigma.fst hfg
    have h2 : p f = p g := congrArg (fun z : Σ x : Vertex m, ↥(U x) => z.2.val) hfg
    funext k
    have hk := congrFun h1 k
    change opp (f k) (p f k) = opp (g k) (p g k) at hk
    rw [h2] at hk
    have a := hp f k
    rw [h2] at a
    have b := hp g k
    revert hk a b
    generalize f k = s
    generalize g k = t
    generalize p g k = u
    cases u <;> cases s <;> cases t <;> simp [opp, side] <;> rintro rfl rfl <;> rfl
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_sigma] at hc
  have hl (x : Vertex m) : Fintype.card ↥(U x) ≤ load p := by
    rw [Fintype.card_coe]
    exact Finset.le_sup (f := fun x => (U x).card) (mem_univ x)
  have ht := hc.trans (sum_le_sum (s := univ) fun x _ => hl x)
  simpa [Face, Vertex, Fintype.card_fun] using ht

theorem lower (m : ℕ) : (3/2 : ℝ)^m ≤ D m := by
  obtain ⟨p,hp,he⟩ := (optimal m).1
  rw [← he, div_pow, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast vertices hp

def C := overhead 3 2
theorem upper (m : ℕ) (hm : 0 < m) : (D m : ℝ) ≤ C * m * (3/2 : ℝ)^m := by
  have hf : ∀ i, (side i).Nonempty := by intro i; cases i <;> simp [side]
  have hw : ∀ j v, 0 ≤ weight j v := by intros; unfold weight; split <;> norm_num
  have hs : ∀ j, ∑ v, weight j v ≤ 3/2 := by
    intro j
    cases j <;> norm_num [Fintype.sum_bool, weight]
  have h : ∀ j i, inc j i → ∀ v ∈ side i, 1 ≤ (side i).card * weight j v := by
    intro j i hj v hv
    cases i with
    | none => cases j <;> cases v <;> norm_num [weight,side]
    | some b => simp [inc, side] at hj hv; simp [weight,side,hj,hv]
  obtain ⟨p,hp,hl⟩ := tensor side inc weight (by norm_num) hf hw hs h m hm
  have he := (optimal m).2 p hp
  obtain ⟨v,_,hv⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun x : Vertex m => (outputs p (together inc) x).card)
  change load p = _ at hv
  rw [hv] at he
  exact (Nat.cast_le.mpr he).trans (by simpa [C] using hl v)


theorem root_limit : Tendsto (fun m : ℕ => (D m : ℝ) ^ (1 / (m : ℝ))) atTop (𝓝 (3/2 : ℝ)) := by
  have hc : 0 < C := overhead_pos _ _
  have hc' : Tendsto (fun m : ℕ => log C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm' : Tendsto (fun m : ℕ => log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl : Tendsto (fun m : ℕ => log (D m : ℝ) / (m : ℝ)) atTop (𝓝 (log (3/2 : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun m : ℕ => log C / m + log (m : ℝ) / m + log (3/2 : ℝ))
        atTop (𝓝 (log (3/2 : ℝ))) by simpa using (hc'.add hm').add_const (log (3/2 : ℝ))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hh := log_le_log (by positivity) (lower m)
      rw [log_pow] at hh
      rwa [le_div_iff₀ hm0, mul_comm]
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h0 : (0 : ℝ) < D m := lt_of_lt_of_le (by positivity) (lower m)
      have hh := log_le_log h0 (upper m hm)
      rw [log_mul (by positivity) (by positivity), log_mul hc.ne' hm0.ne', log_pow] at hh
      rw [div_le_iff₀ hm0, add_mul, add_mul, div_mul_cancel₀ _ hm0.ne', div_mul_cancel₀ _ hm0.ne',
        mul_comm (log (3 / 2 : ℝ))]
      exact hh
  have hr : Tendsto (fun m : ℕ => exp (log (D m : ℝ) / m)) atTop (𝓝 (exp (log (3/2 : ℝ)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hl
  rw [exp_log (by norm_num : (0 : ℝ) < 3/2)] at hr
  apply hr.congr'
  filter_upwards with m
  have h0 : (0 : ℝ) < D m := lt_of_lt_of_le (by positivity) (lower m)
  rw [rpow_def_of_pos h0, mul_one_div]

#print axioms root_limit
#print axioms lower
#print axioms upper
end FDBlock.Cube
