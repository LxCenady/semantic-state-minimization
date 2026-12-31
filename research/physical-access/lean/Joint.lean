import BlindUpper
import Product
import SumLower
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Finite primal/dual certificates for precommitting a page schedule.

A trace is an access path and the symbol that an adaptive sender would return.
A covering label specifies a plan and a fallback BEFORE the path is revealed.
A real implementation must be able to simulate on the chosen pages until
completion or the first missing page. The auxiliary covering argument assumes
no distribution on the traces.
-/
noncomputable section
open scoped Classical
namespace E82.Joint
open Finset
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]

def fits (hit : I → J → Prop) (a : I × M) (x : J × M) : Prop :=
  hit a.1 x.1 ∨ a.2 = x.2

def choices (hit : I → J → Prop) (x : J × M) : Finset (I × M) :=
  univ.filter fun a => fits hit a x

omit [Fintype J] in
theorem count_choices (hit : I → J → Prop) (x : J × M) :
    (choices hit x).card = Fintype.card I + (Fintype.card M - 1) *
       (univ.filter fun p => hit p x.1).card := by
  unfold choices
  rw [BlindUpper.card_filter_pairs]
  calc
    _ = ∑ p, (1 + (Fintype.card M-1)*(if hit p x.1 then 1 else 0)) := by
      apply sum_congr rfl
      intro p _
      by_cases h : hit p x.1
      · have pos : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨x.2⟩
        simp [fits,h]; omega
      · have one : (univ.filter fun g : M => fits hit (p,g) x) = {x.2} := by
          ext g
          simp [fits,h]
        rw [one]; simp [h]
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [sum_boole]

def serves (hit : I → J → Prop) {K : ℕ} (D : Finset (Fin K → I × M)) : Prop :=
  ∀ x : Fin K → J × M, ∃ d ∈ D, ∀ i, fits hit (d i) (x i)

/-- Cost of the EXTRA label only. The adaptive cache is not duplicated. -/
theorem simulate [Nonempty I] [Nonempty M] (hit : I → J → Prop)
    (K a t k : ℕ) (freq : ∀ j, a ≤ (univ.filter fun p => hit p j).card)
    (budget : (Fintype.card I * Fintype.card M)^K ≤
      t * (Fintype.card I + (Fintype.card M-1)*a)^K)
    (size : (Fintype.card J * Fintype.card M)^K < 2^k) :
    ∃ D : Finset (Fin K → I × M), D.card ≤ t*k ∧ serves hit D := by
  let N := fun x : Fin K → J × M => Fintype.piFinset fun i => choices hit (x i)
  have degree (x : Fin K → J × M) :
      (Fintype.card I + (Fintype.card M-1)*a)^K ≤ (N x).card := by
    dsimp only [N]
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ _ : Fin K, (Fintype.card I + (Fintype.card M-1)*a) := by simp
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        rw [count_choices]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (freq _)) _
  have cost : Fintype.card (Fin K → I × M) ≤
      t * (Fintype.card I + (Fintype.card M-1)*a)^K := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using budget
  have h : Fintype.card (Fin K → J × M) < 2^k := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using size
  obtain ⟨D,hD,ok⟩ := Product.greedy_cover degree cost h
  refine ⟨D,hD,?_⟩
  intro x
  obtain ⟨d,hd,hx⟩ := ok x
  exact ⟨d,hd,fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2⟩

variable {P Y C : Type} [Fintype P] [Fintype Y] [AddCommGroup Y] {K : ℕ}

/-- One label, any local schedule, encoder gets the selector after commitment.
No extra channels. Only the label installation can see across all banks. -/
structure Code (pages : I → Finset P) (T : J → Finset P) (Y M C : Type)
    [AddCommGroup Y] (K : ℕ) where
  install : (Fin K → J × (P → Y)) → C
  plan : C → Fin K → I
  send : C → Fin K → J → (P → Y) → M
  out : C → Fin K → M → Y
  localRead : ∀ c i j, SumLower.ReadsOnly (pages (plan c i)) (send c i j)
  ok : ∀ x i, out (install x) i (send (install x) i (x i).1 (x i).2) =
    ∑ u ∈ T (x i).1, (x i).2 u

omit [Fintype I] in
/-- Per-plan upper bound on how many selectors can be fully read, lifted
to a lower bound on the number of labels of any zero-error code. -/
theorem sum_converse [Fintype C] (pages : I → Finset P) (T : J → Finset P)
    (d : ℕ) (full : ∀ j, (T j).Nonempty)
    (cap : ∀ p, (univ.filter fun j => T j ⊆ pages p).card ≤ d)
    (scheme : Code pages T Y M C K) :
    (Fintype.card J * Fintype.card Y)^K ≤ Fintype.card C *
      (Fintype.card J + (Fintype.card M - 1)*d)^K := by
  let U := Fintype.card Y ^ Fintype.card P
  let edge := fun c i => SumLower.successPairs T
    (fun j x => scheme.out c i (scheme.send c i j x))
  let box := fun c => Fintype.piFinset (edge c)
  let h := Fintype.card J + (Fintype.card M - 1)*d
  have count (c : C) : (box c).card * (Fintype.card Y)^K ≤ h^K * U^K := by
    dsimp only [box]
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ i : Fin K, ((edge c i).card * Fintype.card Y) := by
        rw [prod_mul_distrib]; simp
      _ ≤ ∏ _i : Fin K, h*U := prod_le_prod (fun _ _ => Nat.zero_le _)
        fun i _ => SumLower.total_bound T (pages (scheme.plan c i)) d full
          (scheme.send c i) (fun _ => scheme.out c i) (scheme.localRead c i) (cap _)
      _ = _ := by simp [mul_pow]
  have cov : (univ : Finset (Fin K → J × (P → Y))) ⊆ univ.biUnion box := by
    intro x _
    refine mem_biUnion.mpr ⟨scheme.install x,mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact mem_filter.mpr ⟨mem_univ _, scheme.ok x i⟩
  have hp : 0 < U := Nat.pow_pos Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := K) hp)
  calc
    _ = (univ : Finset (Fin K → J × (P → Y))).card * (Fintype.card Y)^K := by
      simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, U,
        mul_pow]
      exact Nat.mul_right_comm _ _ _
    _ ≤ (∑ c, (box c).card) * (Fintype.card Y)^K :=
      Nat.mul_le_mul_right _ ((card_le_card cov).trans card_biUnion_le)
    _ ≤ ∑ _c : C, h^K * U^K := by
      rw [sum_mul]; exact sum_le_sum (fun c _ => count c)
    _ = _ := by simp [h, mul_assoc]

omit [Fintype I] [Fintype J] [Fintype M] [Fintype P] [Fintype Y] in
/-- A product cover of path-message pairs gives an actual code on arbitrary
page values for arbitrary nonuniform schedules. The selector is not visible
to the receiver. -/
theorem sum_from_cover {A : Type} (pages : I → Finset P) (T : J → Finset P)
    (split : Y ≃ A × M) (D : Finset (Fin K → I × M))
    (ok : serves (fun p j => T j ⊆ pages p) D) :
    Nonempty (Code pages T Y M ((Fin K → A) × ↥D) K) := by
  let ans := fun (j : J) (x : P → Y) => ∑ u ∈ T j, x u
  let track := fun (x : Fin K → J × (P → Y)) i => ((x i).1, (split (ans (x i).1 (x i).2)).2)
  unfold serves at ok
  choose label legal hits using ok
  let cache := fun x : Fin K → J × (P → Y) =>
    ((fun i => (split (ans (x i).1 (x i).2)).1), (⟨label (track x),legal _⟩ : ↥D))
  let send := fun (c : (Fin K → A) × ↥D) (i : Fin K) (j : J) (v : P → Y) =>
    if T j ⊆ pages (c.2.val i).1 then (split (ans j v)).2 else (c.2.val i).2
  refine ⟨⟨cache, fun c i => (c.2.val i).1, send,
      fun c i m => split.symm (c.1 i,m),?_,?_⟩⟩
  · intro c i j x y same
    by_cases h : T j ⊆ pages (c.2.val i).1
    · have eq : ans j x = ans j y := sum_congr rfl (fun u hu => same u (h hu))
      simp [send,h,eq]
    · simp [send,h]
  · intro x i
    have val : send (cache x) i (x i).1 (x i).2 = (split (ans (x i).1 (x i).2)).2 := by
      unfold send
      split
      · rfl
      · next miss =>
        have fit := hits (track x) i
        exact Or.resolve_left fit miss
    dsimp only
    rw [val]
    exact split.symm_apply_apply _

omit [Fintype P] [Fintype Y] in
/-- Companion of sum_converse. Multiplicities arise from any rational
row distribution. Column weights can likewise be encoded by repeated
selectors in sum_converse, even if the encoder can see their indices. -/
theorem sum_achievable [Nonempty I] [Nonempty M]
    {A : Type} [Fintype A] (pages : I → Finset P) (T : J → Finset P)
    (split : Y ≃ A × M) (a t k : ℕ)
    (freq : ∀ j, a ≤ (univ.filter fun p => T j ⊆ pages p).card)
    (budget : (Fintype.card I * Fintype.card M)^K ≤
      t * (Fintype.card I + (Fintype.card M-1)*a)^K)
    (size : (Fintype.card J * Fintype.card M)^K < 2^k) :
    ∃ D : Finset (Fin K → I × M),
    Fintype.card ((Fin K → A) × ↥D) ≤ Fintype.card A^K * (t*k) ∧
    Nonempty (Code pages T Y M ((Fin K → A) × ↥D) K) := by
  obtain ⟨D,small,ok⟩ := simulate (fun p j => T j ⊆ pages p) K a t k (by
    intro j
    apply le_trans (freq j)
    apply card_le_card
    intro p hp
    exact (@mem_filter I (fun u => T j ⊆ pages u) (fun _ => Classical.propDecidable _)
      univ p).mpr (mem_filter.mp hp)) budget size
  refine ⟨D,?_,sum_from_cover pages T split D ok⟩
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.mul_le_mul_left _ small

end E82.Joint
#print axioms E82.Joint.count_choices
#print axioms E82.Joint.simulate
#print axioms E82.Joint.sum_converse
#print axioms E82.Joint.sum_from_cover
#print axioms E82.Joint.sum_achievable
