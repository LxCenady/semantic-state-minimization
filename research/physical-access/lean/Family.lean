import Slice
import Mathlib.Data.Finset.Powerset

/-!
A regular hard family. Each page is named by an l-subset of d plan IDs.
Plan i reads the pages containing i. A header asks for one such page.
The set system is the classical set-cover LP gap construction. Here it
is realized as a storage/communication problem with genuine local reads.
-/
noncomputable section
open scoped Classical
namespace E82.Family
open Finset
variable {d l : ℕ}

abbrev Path (d l : ℕ) := ↥((univ : Finset (Fin d)).powersetCard l)

local instance (priority := high) decPath (d l : ℕ) : DecidableEq (Path d l) :=
  fun a b => Classical.propDecidable (a = b)

def pages (d l : ℕ) (i : Fin d) : Finset (Path d l) :=
  univ.filter fun t => i ∈ t.val

def want (d l : ℕ) (t : Path d l) : Finset (Path d l) := {t}

theorem path_count (d l : ℕ) : Fintype.card (Path d l) = d.choose l := by
  simp only [Path, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

theorem hit (i : Fin d) (t : Path d l) : want d l t ⊆ pages d l i ↔ i ∈ t.val := by
  simp [want, pages]

theorem plan_frequency (t : Path d l) :
    (univ.filter fun i => want d l t ⊆ pages d l i).card = l := by
  have h : (univ.filter fun i => want d l t ⊆ pages d l i) = t.val := by
    ext i
    simp [hit]
  rw [h]
  exact (mem_powersetCard.mp t.property).2

theorem path_cap (i : Fin d) :
    (univ.filter fun t => want d l t ⊆ pages d l i).card ≤ (d-1).choose (l-1) := by
  let other := (univ : Finset (Fin d)).erase i
  have eq : (other.powersetCard (l-1)).card = (d-1).choose (l-1) := by
    simp [other, card_erase_of_mem (mem_univ i)]
  rw [← eq]
  refine card_le_card_of_injOn (fun t : Path d l => t.val.erase i) ?_ ?_
  · intro t ht
    have m := (hit i t).mp (mem_filter.mp ht).2
    exact mem_powersetCard.mpr ⟨erase_subset_erase i (subset_univ t.val), by
      rw [card_erase_of_mem m, (mem_powersetCard.mp t.property).2]⟩
  · intro a ha b hb same
    have ma := (hit i a).mp (mem_filter.mp ha).2
    have mb := (hit i b).mp (mem_filter.mp hb).2
    exact Subtype.ext ((insert_erase ma).symm.trans
      ((congrArg (insert i) same).trans (insert_erase mb)))

theorem coefficient (hd : 0 < d) (hl : 0 < l) :
    d * (d-1).choose (l-1) = d.choose l * l := by
  simpa only [show (d-1).succ = d by omega, show (l-1).succ = l by omega]
    using Nat.succ_mul_choose_eq (d-1) (l-1)

/-- No set of d-l plans hits every l-subset. -/
theorem hard (hl : l ≤ d) (B : Type) [Fintype B]
    (cv : Schedule.PlanCover (pages d l) (want d l) B 1) :
    d-l+1 ≤ Fintype.card B := by
  obtain ⟨plan,ok⟩ := cv
  let used := univ.image fun c : B => plan c 0
  have bound : used.card ≤ Fintype.card B := card_image_le.trans_eq card_univ
  by_contra! few
  have big : l ≤ usedᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨s,sub,sz⟩ := exists_subset_card_eq big
  let t : Path d l := ⟨s,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
  obtain ⟨c,hc⟩ := ok (fun _ => t)
  have no := mem_compl.mp (sub ((hit _ t).mp (hc 0)))
  exact no (mem_image.mpr ⟨c,mem_univ _,rfl⟩)

theorem easy (hl : 0 < l) (fit : l ≤ d) :
    ∃ B : Finset (Fin d), B.card = d-l+1 ∧
      Schedule.PlanCover (pages d l) (want d l) (↥B) 1 := by
  have enough : d-l+1 ≤ (univ : Finset (Fin d)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨B,_,size⟩ := exists_subset_card_eq enough
  refine ⟨B,size,fun c _ => c.val, fun path => ?_⟩
  have somePlan : ∃ i ∈ B, i ∈ (path 0).val := by
    by_contra! avoid
    have sub : (path 0).val ⊆ Bᶜ :=
      fun i hi => mem_compl.mpr (fun h => avoid i h hi)
    have cut := card_le_card sub
    rw [(mem_powersetCard.mp (path 0).property).2, card_compl, Fintype.card_fin] at cut
    omega
  obtain ⟨i,inB,ok⟩ := somePlan
  exact ⟨⟨i,inB⟩, fun j => by rw [Subsingleton.elim j 0]; exact (hit i _).mpr ok⟩

/-- Joint lower bound for any split into a tail of length s and k more banks. -/
theorem converse {C Y M : Type} [Fintype C] [Fintype Y] [Fintype M] [AddCommGroup Y]
    (hl : l ≤ d) (s k : ℕ) (code : Joint.Code (pages d l) (want d l) Y M C (s+k)) :
    min (d-l+1) (Fintype.card Y ^ s) * (d.choose l * Fintype.card Y)^k ≤
      Fintype.card C * (d.choose l + (Fintype.card M - 1)*(d-1).choose (l-1))^k := by
  rw [← path_count]
  exact Slice.block_lower _ _ _ _ (fun j => ⟨j,mem_singleton_self _⟩)
    path_cap (hard hl) code

/-- Finite schedule-only upper bound for any instance family. -/
theorem cover_upper {I J P : Type} [Fintype I] [Nonempty I] [Fintype J]
    (A : I → Finset P) (T : J → Finset P) (K a t k : ℕ)
    (freq : ∀ j, a ≤ (univ.filter fun i => T j ⊆ A i).card)
    (budget : Fintype.card I ^ K ≤ t * a^K)
    (size : Fintype.card J ^ K < 2^k) :
    ∃ D : Finset (Fin K → I), D.card ≤ t*k ∧ Schedule.PlanCover A T (↥D) K := by
  let N := fun x : Fin K → J => Fintype.piFinset fun i => univ.filter fun p => T (x i) ⊆ A p
  have degree (x : Fin K → J) : a^K ≤ (N x).card := by
    unfold N
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ _i : Fin K, a := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => freq _
  have cost : Fintype.card (Fin K → I) ≤ t * a^K := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using budget
  have bound : Fintype.card (Fin K → J) < 2^k := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using size
  obtain ⟨D,hD,ok⟩ := Product.greedy_cover degree cost bound
  refine ⟨D, hD, fun c i => c.val i, fun x => ?_⟩
  obtain ⟨p,hp,good⟩ := ok x
  exact ⟨⟨p,hp⟩,fun i => (mem_filter.mp (Fintype.mem_piFinset.mp good i)).2⟩

theorem achievable (d l K t k : ℕ) [NeZero d] (Y : Type) [AddCommGroup Y]
    (budget : d^K ≤ t * l^K) (size : d.choose l ^ K < 2^k) :
    ∃ D : Finset (Fin K → Fin d), D.card ≤ t*k ∧
      Nonempty (Joint.Code (pages d l) (want d l) Y Y (↥D) K) := by
  obtain ⟨D,hD,ok⟩ := cover_upper (pages d l) (want d l) K l t k
    (fun j => (plan_frequency j).ge) (by simpa using budget)
    (by simpa only [path_count] using size)
  exact ⟨D,hD,Schedule.sufficient ok⟩

end E82.Family
#print axioms E82.Family.path_count
#print axioms E82.Family.hit
#print axioms E82.Family.plan_frequency
#print axioms E82.Family.path_cap
#print axioms E82.Family.coefficient
#print axioms E82.Family.hard
#print axioms E82.Family.easy
#print axioms E82.Family.converse
#print axioms E82.Family.cover_upper
#print axioms E82.Family.achievable
