import Joint
import Mathlib.Algebra.Group.Fin.Basic

/-!
A total page budget for precommitted, single-selector requests. The state
may divide its budget unevenly among the K banks. Only installed words
must obey the cap. Every selector and every vector of page contents is
permitted, independently across banks. Message and state have fixed width.
-/

noncomputable section
open scoped Classical

namespace E83.Budget
open Finset E82

/-- The integer supporting bound is sharp at r = 1 and 2 for the leading term. -/
theorem linear_le_pow (r : ℕ) : 2 * r ≤ 2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    by_cases h : r = 0
    · subst r; decide
    · omega

/-- Includes a bank that receives no precommitted page. -/
theorem local_factor {n m : ℕ} (hm : n ≤ m) (r : ℕ) :
    2 * (n + (m-1) * r) ≤ 2^r * (m+n) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst r
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul]
    omega
  · have ha := linear_le_pow r
    have hb : 2 ≤ 2^r := by omega
    calc
      _ ≤ 2 * (n + m * r) := Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
      _ = 2 * n + (2*r) * m := by rw [mul_add]; ac_rfl
      _ ≤ 2^r * n + 2^r * m := Nat.add_le_add (Nat.mul_le_mul_right _ hb)
        (Nat.mul_le_mul_right _ ha)
      _ = _ := by rw [mul_add, add_comm]

/-- An integer version of (1+x)^K ≤ 1/(1-Kx) on the relevant interval. -/
theorem geometric (K m n : ℕ) (hm : K*n ≤ m) :
    (m - K*n) * (m+n)^K ≤ m * m^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul] at hm ⊢
    have step : (m - (K*n+n)) * (m+n) ≤ (m - K*n) * m := by
      let r := m - (K*n+n)
      have eq : r+n = m-K*n := by dsimp [r]; omega
      calc
        _ = r * m + r * n := Nat.mul_add _ _ _
        _ ≤ r * m + m * n := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
        _ = _ := by rw [← eq, add_mul, Nat.mul_comm n m]
    rw [Nat.pow_succ', Nat.pow_succ, ← mul_assoc]
    calc
      _ ≤ (m - K*n) * m * (m+n)^K := Nat.mul_le_mul_right _ step
      _ = (m - K*n) * (m+n)^K * m := Nat.mul_right_comm _ _ _
      _ ≤ m * m^K * m := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := mul_assoc _ _ _

theorem strict_factor {K m n : ℕ} (wide : 2*K*n < m) :
    (m+n)^K < 2 * m^K := by
  rw [Nat.mul_assoc] at wide
  have hm : 0 < m := by omega
  have positive : 0 < (m+n)^K := Nat.pow_pos (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  calc
    _ < (2 * (m - K*n)) * (m+n)^K := Nat.mul_lt_mul_of_pos_right (by omega) positive
    _ ≤ 2 * (m * m^K) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (geometric K m n (by omega))
    _ = _ := mul_left_comm _ _ _

variable {I P Y M C : Type} [Fintype P] [Fintype Y] [AddCommGroup Y]
  [Fintype M] [Fintype C] {K d w b S A : ℕ} {pages : I → Finset P}

omit [Fintype C] in
/-- For a fixed state and bank, count successful selected pages and data
vectors over the full domain. Exactly the preselected addresses are hits. -/
theorem bank_count (code : Joint.Code pages (fun j : P => {j}) Y M C K)
    (c : C) (i : Fin K) :
    (SumLower.successPairs (fun j : P => {j})
      (fun j x => code.out c i (code.send c i j x))).card * Fintype.card Y ≤
      (Fintype.card P + (Fintype.card M - 1) * (pages (code.plan c i)).card) *
        Fintype.card Y ^ Fintype.card P := by
  refine SumLower.total_bound (fun j : P => {j}) (pages (code.plan c i)) _
    (fun j => ⟨j, mem_singleton_self _⟩) (code.send c i)
    (fun _ => code.out c i) (code.localRead c i) ?_
  apply card_le_card
  intro j hj
  exact (mem_filter.mp hj).2 (mem_singleton_self j)

/-- The plan for every installed cache word satisfies a joint page
bound. No page-count restriction is placed on an unused state. -/
theorem volume (code : Joint.Code pages (fun j : P => {j}) Y M C K)
    (hm : Fintype.card P ≤ Fintype.card M)
    (budget : ∀ z, (∑ i, (pages (code.plan (code.install z) i)).card) ≤ A) :
    (Fintype.card P * Fintype.card Y * 2)^K ≤
      Fintype.card C * 2^A * (Fintype.card M + Fintype.card P)^K := by
  let U := Fintype.card Y ^ Fintype.card P
  let B := Fintype.card M + Fintype.card P
  let edge := fun c i => SumLower.successPairs (fun j : P => {j})
    (fun j x => code.out c i (code.send c i j x))
  let box := fun c => Fintype.piFinset (edge c)
  let used := univ.image code.install
  have count (c : C) (hc : c ∈ used) :
      (box c).card * (Fintype.card Y * 2)^K ≤ 2^A * B^K * U^K := by
    let r := fun i => (pages (code.plan c i)).card
    have cap : (∑ i, r i) ≤ A := by
      obtain ⟨z, _, hz⟩ := mem_image.mp hc
      dsimp only [r]
      rw [← hz]
      exact budget z
    have one (i : Fin K) :
        (edge c i).card * (Fintype.card Y * 2) ≤ 2^(r i) * B * U := by
      calc
        _ = 2 * ((edge c i).card * Fintype.card Y) := by ac_rfl
        _ ≤ 2 * ((Fintype.card P + (Fintype.card M - 1) * r i) * U) :=
          Nat.mul_le_mul_left _ (bank_count code c i)
        _ ≤ 2^(r i) * B * U := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (local_factor hm _)
    dsimp only [box]
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ i, ((edge c i).card * (Fintype.card Y * 2)) := by
        rw [prod_mul_distrib]; simp
      _ ≤ ∏ i, 2^(r i) * B * U :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => one i)
      _ = 2^(∑ i, r i) * B^K * U^K := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum]
        simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) cap))
  have cov : (univ : Finset (Fin K → P × (P → Y))) ⊆ used.biUnion box := by
    intro z _
    refine mem_biUnion.mpr ⟨code.install z, mem_image_of_mem _ (mem_univ z),
      Fintype.mem_piFinset.mpr ?_⟩
    exact fun i => mem_filter.mpr ⟨mem_univ _, code.ok z i⟩
  have pos : 0 < U := Nat.pow_pos Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := K) pos)
  calc
    _ = (univ : Finset (Fin K → P × (P → Y))).card * (Fintype.card Y * 2)^K := by
      simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, U, mul_pow]
      ac_rfl
    _ ≤ (∑ c ∈ used, (box c).card) * (Fintype.card Y * 2)^K :=
      Nat.mul_le_mul_right _ ((card_le_card cov).trans card_biUnion_le)
    _ ≤ ∑ _c ∈ used, 2^A * B^K * U^K := by
      rw [sum_mul]
      exact sum_le_sum count
    _ = used.card * (2^A * B^K * U^K) := sum_const_nat fun _ _ => rfl
    _ ≤ Fintype.card C * (2^A * B^K * U^K) :=
      Nat.mul_le_mul_right _ (used.card_le_univ)
    _ = _ := by simp only [B, mul_assoc]

/-- A joint lower bound for any cache with at most 2^S possible words.
The width w need not exceed b. All arithmetic, including rounding to a
whole bit using a strict factor of two, is exact. -/
theorem tradeoff (code : Joint.Code pages (fun j : P => {j}) Y M C K)
    (hP : Fintype.card P = 2^d) (hY : Fintype.card Y = 2^w)
    (hM : Fintype.card M = 2^b) (hC : Fintype.card C ≤ 2^S)
    (hK : 0 < K) (wide : 2*K*2^d < 2^b)
    (budget : ∀ z, (∑ i, (pages (code.plan (code.install z) i)).card) ≤ A) :
    K * (w+d+1) ≤ S + A + K*b := by
  have hm : Fintype.card P ≤ Fintype.card M := by
    rw [hP, hM]
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2*K by omega)).trans wide.le
  have hv := volume code hm budget
  rw [hP, hY, hM] at hv
  apply Nat.lt_succ_iff.mp
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^d * 2^w * 2)^K := by
      rw [Nat.mul_comm K, pow_mul, pow_succ, pow_add, Nat.mul_comm (2^w)]
    _ ≤ Fintype.card C * 2^A * (2^b + 2^d)^K := hv
    _ ≤ 2^S * 2^A * (2^b + 2^d)^K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
    _ < 2^S * 2^A * (2 * (2^b)^K) := Nat.mul_lt_mul_of_pos_left
      (strict_factor wide) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = _ := by
      rw [pow_succ, pow_add, pow_add, Nat.mul_comm K b, pow_mul]
      ac_rfl

/-- Equivalent form using truncated subtraction on the total width of each
bank, so this also covers w < b. -/
theorem truncated (code : Joint.Code pages (fun j : P => {j}) Y M C K)
    (hP : Fintype.card P = 2^d) (hY : Fintype.card Y = 2^w)
    (hM : Fintype.card M = 2^b) (hC : Fintype.card C ≤ 2^S)
    (hK : 0 < K) (wide : 2*K*2^d < 2^b)
    (budget : ∀ z, (∑ i, (pages (code.plan (code.install z) i)).card) ≤ A) :
    K * (w+d+1-b) ≤ S + A := by
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  exact tradeoff code hP hY hM hC hK wide budget

/-- For b ≤ w, add the page charge to storage and compare with the
nonnegative residual width w-b plus the address and one more bit. -/
theorem residual (code : Joint.Code pages (fun j : P => {j}) Y M C K)
    (hP : Fintype.card P = 2^d) (hY : Fintype.card Y = 2^w)
    (hM : Fintype.card M = 2^b) (hC : Fintype.card C ≤ 2^S)
    (hK : 0 < K) (wide : 2*K*2^d < 2^b) (hb : b ≤ w)
    (budget : ∀ z, (∑ i, (pages (code.plan (code.install z) i)).card) ≤ A) :
    K * (w-b+d+1) ≤ S + A := by
  rw [show w-b+d+1 = w+d+1-b by omega]
  exact truncated code hP hY hM hC hK wide budget

/-- In particular, sending a whole page leaves the exact address-width
term. The pages may be divided among the banks using the installed state. -/
theorem full_reply (code : Joint.Code pages (fun j : P => {j}) Y Y C K)
    (hP : Fintype.card P = 2^d) (hY : Fintype.card Y = 2^w)
    (hC : Fintype.card C ≤ 2^S) (hK : 0 < K) (wide : 2*K*2^d < 2^w)
    (budget : ∀ z, (∑ i, (pages (code.plan (code.install z) i)).card) ≤ A) :
    K * (d+1) ≤ S + A := by
  simpa only [Nat.sub_self, Nat.zero_add] using
    residual code hP hY hY hC hK wide le_rfl budget

end E83.Budget

#print axioms E83.Budget.linear_le_pow
#print axioms E83.Budget.local_factor
#print axioms E83.Budget.geometric
#print axioms E83.Budget.strict_factor
#print axioms E83.Budget.bank_count
#print axioms E83.Budget.volume
#print axioms E83.Budget.tradeoff
#print axioms E83.Budget.truncated
#print axioms E83.Budget.residual
#print axioms E83.Budget.full_reply
