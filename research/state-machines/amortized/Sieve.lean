import Cases
import Rare
noncomputable section
open Finset Split FDBlock Real
namespace FDStar
def N (n : ℕ) := 8^(n+1)
def cap (n : ℕ) := 2^(2*n+1)
lemma size (n) : Fintype.card (W n) = N n := by simp [W,L,B,Fintype.card_fun,N]
lemma cap_log (n) : 3 * log (cap n) ≤ 2 * log ((N n:ℝ)+1) := by
  have ht : (cap n)^3 ≤ (N n)^2 := by
    unfold cap N
    rw [show (8:ℕ)=2^3 by decide,← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (0:ℝ) < cap n := by unfold cap; positivity
  have hh : (cap n:ℝ)^3 ≤ ((N n:ℝ)+1)^2 := by
    apply le_trans (b := (N n:ℝ)^2) (by exact_mod_cast ht)
    gcongr; linarith
  have hl := log_le_log (by positivity) hh
  rw [log_pow,log_pow] at hl
  norm_num at hl
  exact hl

variable {n k E : ℕ} {sigma2 : Equiv.Perm (W n)}

lemma label_info (sigma2 : Equiv.Perm (W n)) :
    ∃ z : W n → Fin (need sigma2), follows z (spin n) ∧ follows z sigma2 ∧
      ∀ i, (cell z i).card ≤ cap n := by
  classical
  obtain ⟨S,t,z,r,hh,he⟩ := (show feasible sigma2 (need sigma2) from Nat.find_spec (existsSize sigma2))
  let e := Fintype.equivFinOfCardEq he
  let c (x : W n) := e (z (root x))
  have both (w : Equiv.Perm (W n)) (a : Option Act) (h : ∀ x, act sigma2 (root x) a = root (w x)) :
      follows c w := by
    have hs (s : S) := hh.2.2 s a
    choose d hd using hs
    have hz (x) := hd (z (root x)) (root x) rfl
    choose b hb using hz
    refine ⟨fun i j => e (d (e.symm i) j), b,fun x => ?_⟩
    simp only [c,e.symm_apply_apply,← h,hb]
  refine ⟨c,both _ (some .rot) (fun _ => rfl),both _ none (fun _ => rfl),fun i => ?_⟩
  apply le_trans _ (root_cell hh (e.symm i))
  apply card_le_card
  intro x hx
  exact mem_cell.mpr (by rw [← mem_cell.mp hx]; simp [c])

def bad (n E : ℕ) : Finset (Equiv.Perm (W n)) :=
  univ.filter fun sigma2 => 3*need sigma2 + 52*E ≤ N n

lemma alternatives (D : Finset (W n)) (hd : Starts (spin n) D)
    (hD : D.card ≤ E) (hk : N n < k*E) :
    bad n E ⊆ many (spin n) ((N n-52*E)/3) E (N n-46*E) (2^k) ∪
      many (spin n) (2*E) (5*E) (42*E) (cap n) := by
  classical
  intro p hp
  have hn := (mem_filter.mp hp).2
  obtain ⟨z,hs,hr,hb⟩ := label_info p
  obtain ⟨m,hm,hk',ht⟩ := find_cut z k E (by rwa [size])
  by_cases hc : (select z (heavy z m)).card ≤ 46*E
  · apply mem_union_left
    apply mem_biUnion.mpr
    have h : (live z).card ≤ need p := (card_le_univ _).trans (by simp)
    have ha := small_cut m E D hd hD hs hr hc hk'
    rw [size] at ha
    refine ⟨(live z).card,mem_range.mpr (by omega),?_⟩
    unfold event
    exact mem_filter.mpr ⟨mem_univ _,ha⟩
  · apply mem_union_right
    apply mem_biUnion.mpr
    have h : (heavy z m).card ≤ 2*E := (Nat.le_mul_of_pos_left _ hm).trans ht
    refine ⟨(heavy z m).card,mem_range.mpr (by omega),?_⟩
    unfold event
    exact mem_filter.mpr ⟨mem_univ _,big_cut m E _ D hd hD hs hr hb (lt_of_not_ge hc) ht⟩

lemma finite_bad (D : Finset (W n)) (hd : Starts (spin n) D) (hD : D.card ≤ E)
    (hk : N n < k*E) (hs : 52*E ≤ N n)
    (hl : (k:ℝ) * (21 + log ((2:ℝ)^k)) ≤ log ((N n:ℝ)+1)) :
    ((bad n E).card : ℝ) ≤ 2 * ((N n:ℝ)+1) * ((N n).factorial * exp (-(N n : ℝ))) := by
  have hn : 0 < N n := by unfold N; positivity
  have h0 : 0 ≤ log ((2:ℝ)^k) := log_nonneg (one_le_pow₀ (by norm_num))
  have ha : (N n : ℝ) * (21 + log ((2:ℝ)^k)) ≤ E * log ((N n:ℝ)+1) := by
    apply le_trans (b := (k : ℝ)*E * (21 + log ((2:ℝ)^k)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (by positivity)
    · rw [mul_comm (k:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
  have he : 21 * (N n : ℝ) ≤ E * log ((N n:ℝ)+1) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N n)) h0]
  have hm : (N n : ℝ) * log (↑(2^k : ℕ)) ≤ E * log ((N n:ℝ)+1) := by
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) (N n))]
  have h1 := rare (spin n) (T := (N n-52*E)/3) (size n) hn (show 0 < 2^k by positivity)
    (by omega) (Nat.sub_le _ (46*E)) (L := E)
    (fun _ ht => small_cost (by omega) he (Nat.one_le_pow _ _ (by decide)) hm)
  have h2 := rare (spin n) (T := 2*E) (L := 5*E) (A := 42*E) (size n) hn
    (show 0 < cap n by unfold cap; positivity) (by omega) (by omega)
    (fun _ ht => large_cost ht he (cap_log _))
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card (alternatives D hd hD hk)).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  linarith
#print axioms finite_bad
end FDStar
