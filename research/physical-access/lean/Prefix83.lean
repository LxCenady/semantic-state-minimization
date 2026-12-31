import Exact83
import Mathlib.Logic.Equiv.Fin.Basic

/-!
An answer prefix augments the address state, and an existing whole-page
code runs on the b low bits of every page. Thus plans and their budgets
are unchanged. Only preselected pages may influence the online sender.
-/

noncomputable section
open scoped Classical

namespace E83.Prefix
open E82 E83.Tight Finset

variable {P : Type} {K d w b A S : ℕ}

/-- Split an actual w-bit value into its high w-b bits and low b bits. -/
def splitPage (hb : b ≤ w) : Bits w ≃ Bits (w-b) × Bits b :=
  (finCongr (show 2^w = 2^(w-b) * 2^b by rw [← pow_add, Nat.sub_add_cancel hb])).trans
    finProdFinEquiv.symm

theorem split_values (hb : b ≤ w) (v : Bits w) :
    (splitPage hb v).1.val = v.val / 2^b ∧ (splitPage hb v).2.val = v.val % 2^b :=
  ⟨rfl, rfl⟩

/-- Pack the old state together with the K selected answer prefixes. -/
def pack (S K r : ℕ) : Bits S × (Fin K → Bits r) ≃ Bits (S + K*r) :=
  Fintype.equivOfCardEq (by
    simp only [Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ← pow_mul, Nat.mul_comm r K, pow_add])

abbrev DB (P : Type) (K w : ℕ) := Fin K → P × (P → Bits w)

abbrev Code (P : Type) (K w b S : ℕ) :=
  Joint.Code (fun R : Finset P => R) (fun j : P => {j}) (Bits w) (Bits b) (Bits S) K

def low (hb : b ≤ w) (v : P → Bits w) : P → Bits b :=
  fun j => (splitPage hb (v j)).2

def project (hb : b ≤ w) (z : DB P K w) : DB P K b :=
  fun i => ((z i).1, low hb (z i).2)

def high (hb : b ≤ w) (z : DB P K w) (i : Fin K) : Bits (w-b) :=
  (splitPage hb ((z i).2 (z i).1)).1

/-- The old code only sees the low-bit data. No code-specific assumption
about the relation between its messages and its decoder is needed. -/
def liftCode (hb : b ≤ w) (base : Code P K b b S) : Code P K w b (S + K*(w-b)) where
  install z := pack S K (w-b) (base.install (project hb z), high hb z)
  plan c := base.plan ((pack S K (w-b)).symm c).1
  send c i j v := base.send ((pack S K (w-b)).symm c).1 i j (low hb v)
  out c i msg := (splitPage hb).symm
    (((pack S K (w-b)).symm c).2 i, base.out ((pack S K (w-b)).symm c).1 i msg)
  localRead := by
    intro c i j x y same
    apply base.localRead
    intro q hq
    exact congrArg (fun v => (splitPage hb v).2) (same q hq)
  ok := by
    intro z i
    simp only [Equiv.symm_apply_apply, sum_singleton]
    have recovered := base.ok (project hb z) i
    rw [sum_singleton] at recovered
    change (splitPage hb).symm (high hb z i, base.out (base.install (project hb z)) i
      (base.send (base.install (project hb z)) i (project hb z i).1 (project hb z i).2)) = _
    rw [recovered]
    exact (splitPage hb).symm_apply_apply ((z i).2 (z i).1)

/-- On every installation, the new page set is exactly the old one on
the projected input. In particular there is no extra online prefix read. -/
theorem same_plan (hb : b ≤ w) (base : Code P K b b S) (z : DB P K w) (i : Fin K) :
    (liftCode hb base).plan ((liftCode hb base).install z) i =
      base.plan (base.install (project hb z)) i := by
  simp only [liftCode, Equiv.symm_apply_apply]

/-- The admissible budget range ensures that subtraction of A never
consumes any of the high bits. -/
theorem width_eq (hd : 1 ≤ d) (hi : A ≤ 2 * K) (w b : ℕ) :
    K * (w-b+d+1) - A = (K * (d+1) - A) + K*(w-b) := by
  have h : A ≤ K * (d+1) := by
    rw [Nat.mul_comm K]
    exact hi.trans (Nat.mul_le_mul_right _ (by omega))
  rw [show w-b+d+1 = (d+1)+(w-b) by omega, Nat.mul_add]
  omega

/-- Exact construction without a wide-message hypothesis. Even uninstalled
states obey the same total budget for this particular code. -/
theorem at_budget [Fintype P] (hd : 1 ≤ d) (size : Fintype.card P = 2^d)
    (lo : K ≤ A) (hi : A ≤ 2 * K) (hb : b ≤ w) :
    ∃ code : Code P K w b (K * (w-b+d+1) - A),
      ∀ c, (∑ i, (code.plan c i).card) = A := by
  rw [width_eq hd hi]
  obtain ⟨base, cost⟩ := Tight.at_budget hd size lo hi b
  exact ⟨liftCode hb base, fun c => cost ((pack _ _ _).symm c).1⟩

/-- Arbitrary coded resident states and arbitrary plan subsets. Only
installed inputs are subject to the total page constraint. -/
def Feasible (P : Type) (K w b A S : ℕ) : Prop :=
  ∃ code : Code P K w b S,
    ∀ z, (∑ i, (code.plan (code.install z) i).card) ≤ A

theorem lift_feasible (hb : b ≤ w) (h : Tight.Feasible P K b A S) :
    Feasible P K w b A (S + K*(w-b)) := by
  obtain ⟨base, cost⟩ := h
  refine ⟨liftCode hb base, fun z => ?_⟩
  simp only [same_plan]
  exact cost (project hb z)

/-- The converse uses all admissible codes, including those mixing address
bits with contents and redistributing probes according to the installed word. -/
theorem feasible_iff [Fintype P] (size : Fintype.card P = 2^d) (hd : 1 ≤ d)
    (hK : 0 < K) (lo : K ≤ A) (hi : A ≤ 2 * K) (hb : b ≤ w)
    (wide : 2*K*2^d < 2^b) :
    Feasible P K w b A S ↔ K * (w-b+d+1) - A ≤ S := by
  constructor
  · rintro ⟨code, cost⟩
    exact Nat.sub_le_iff_le_add.mpr (Budget.residual code size (Fintype.card_fin _)
      (Fintype.card_fin _) (Fintype.card_fin _).le hK wide hb cost)
  · intro h
    rw [width_eq hd hi] at h
    have le : K * (d+1) - A ≤ S - K*(w-b) := by omega
    have plug : (S - K*(w-b)) + K*(w-b) = S := by omega
    have padded := Exact.pad (Tight.feasible_at_budget hd size lo hi b) le
    simpa only [plug] using lift_feasible hb padded

/-- The least possible number of resident bits at this budget. -/
theorem minimum_bits [Fintype P] (size : Fintype.card P = 2^d) (hd : 1 ≤ d)
    (hK : 0 < K) (lo : K ≤ A) (hi : A ≤ 2 * K) (hb : b ≤ w)
    (wide : 2*K*2^d < 2^b) :
    IsLeast {S : ℕ | Feasible P K w b A S} (K * (w-b+d+1) - A) :=
  ⟨(feasible_iff size hd hK lo hi hb wide).mpr le_rfl,
    fun _ h => (feasible_iff size hd hK lo hi hb wide).mp h⟩

end E83.Prefix

#print axioms E83.Prefix.split_values
#print axioms E83.Prefix.same_plan
#print axioms E83.Prefix.width_eq
#print axioms E83.Prefix.at_budget
#print axioms E83.Prefix.lift_feasible
#print axioms E83.Prefix.feasible_iff
#print axioms E83.Prefix.minimum_bits
