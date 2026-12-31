import Budget83
import Tight83

/-!
Exact storage frontier under a total precommitted page budget. Only
the budget of installed states is constrained. The converse applies
to arbitrary coded states and arbitrary read subsets. The construction
uses singleton and two-page reads at every budget in the stated range.
-/

noncomputable section
open scoped Classical

namespace E83.Exact

open E83.Tight

variable {P : Type} {K b A S S' d : ℕ}

/-- Increasing word width preserves the selected reads of every actual
installation. No new observations are needed at the sender. -/
theorem pad (ok : Feasible P K b A S) (le : S ≤ S') : Feasible P K b A S' := by
  obtain ⟨code, budget⟩ := ok
  have card : Fintype.card (Bits S) ≤ Fintype.card (Bits S') := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) le
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le card
  let dec := Function.invFun enc
  have inv : ∀ c, dec (enc c) = c := Function.leftInverse_invFun enc.injective
  refine ⟨⟨fun z => enc (code.install z), fun c => code.plan (dec c),
    fun c => code.send (dec c), fun c => code.out (dec c),
    fun c => code.localRead (dec c), ?_⟩, ?_⟩
  · intro z i
    simpa only [inv] using code.ok z i
  · intro z
    simpa only [inv] using budget z

/-- A direct characterization at every integer width, with the same
zero-error protocol and budget definition in both directions. -/
theorem feasible_iff [Fintype P] (size : Fintype.card P = 2 ^ d) (hd : 1 ≤ d)
    (hK : 0 < K) (lo : K ≤ A) (hi : A ≤ 2 * K) (wide : 2 * K * 2 ^ d < 2 ^ b) :
    Feasible P K b A S ↔ K * (d + 1) - A ≤ S := by
  constructor
  · rintro ⟨code, budget⟩
    apply Nat.sub_le_iff_le_add.mpr
    exact Budget.full_reply code size (Fintype.card_fin _) (Fintype.card_fin _).le hK wide budget
  · exact pad (feasible_at_budget hd size lo hi b)

/-- A finite optimum over all feasible coded protocols. -/
theorem minimum_bits [Fintype P] (size : Fintype.card P = 2 ^ d) (hd : 1 ≤ d)
    (hK : 0 < K) (lo : K ≤ A) (hi : A ≤ 2 * K) (wide : 2 * K * 2 ^ d < 2 ^ b) :
    IsLeast {S : ℕ | Feasible P K b A S} (K * (d + 1) - A) :=
  ⟨feasible_at_budget hd size lo hi b,
    fun _ ok => (feasible_iff size hd hK lo hi wide).mp ok⟩

end E83.Exact

#print axioms E83.Exact.pad
#print axioms E83.Exact.feasible_iff
#print axioms E83.Exact.minimum_bits
