import E84Codec
import E84Refine

/-! Public predicates, a finite wire budget and their interface.
The arithmetic encoder is interpreted over unbounded integers. The outer
transport frame and the order/permutation used by an application are separate. -/
open Finset
namespace E84
variable {α : Type} [DecidableEq α]

theorem union_answers (M : Finset (Finset α)) (X Y : Finset α) :
    X ∩ M.biUnion id = Y ∩ M.biUnion id ↔ ∀ V ∈ M, X ∩ V = Y ∩ V := by
  constructor
  · intro eq V hv
    have hs : V ⊆ M.biUnion id := fun x hx => mem_biUnion.mpr ⟨V,hv,hx⟩
    calc
      X ∩ V = X ∩ M.biUnion id ∩ V := by rw [inter_assoc,inter_eq_right.mpr hs]
      _ = Y ∩ V := by rw [eq,inter_assoc,inter_eq_right.mpr hs]
  · intro e
    ext i
    by_cases h : i ∈ M.biUnion id
    · obtain ⟨V,hv,hi⟩ := mem_biUnion.mp h
      have h1 : i ∈ X ∩ V ↔ i ∈ Y ∩ V := by rw [e V hv]
      change i ∈ V at hi
      simpa [h,hi] using h1
    · simp [h]

lemma projected_le {U V : Finset α} {k i : ℕ} (h : V ⊆ U)
    (hi : i ∈ window U.card k V.card) :
    bits (V.card.choose i) ≤ bits (visible U V k).card := by
  have ha := card_filter_le (visible U V k) (fun x => x.card=i)
  rw [known_count h hi,card_powersetCard] at ha
  exact bits_mono ha

namespace Arith

def bytes (b : ℕ) := (b+7)/8
def packet (m k v payload : ℕ) :=
  if v=0 ∨ k=0 ∨ k=m then 0 else
    min (1+bytes v) ((if v<m then 9 else 5)+bytes payload)

lemma inner_budget (m k v payload : ℕ) : packet m k v payload * 8 ≤ payload+79 := by
  unfold packet bytes
  split_ifs <;> omega

theorem projection_packet {U V : Finset α} {k i : ℕ} (h : V ⊆ U)
    (hi : i ∈ window U.card k V.card) (hv : V.card ≤ limit)
    {xs : List Bool} {r w p d : ℕ} (u : Run V.card i 0 (4*Q) xs r w)
    (ht : Tally r p d) :
    packet U.card k V.card (finish V.card i p d) ≤ bytes (bits (visible U V k).card)+10 := by
  have hl := terminated hv u ht
  have hh := projected_le h hi
  have hb := inner_budget U.card k V.card (finish V.card i p d)
  unfold bytes
  omega

/-- One record of a disjoint reveal, storing exactly the data needed for
an upper bound on the payload. -/
structure Reveal where
  m : ℕ
  k : ℕ
  v : ℕ
  i : ℕ
  xs : List Bool
  shifts : ℕ
  width : ℕ
  p : ℕ
  d : ℕ
  legal : i ≤ v
  small : v ≤ limit
  trace : Run v i 0 (4*Q) xs shifts width
  tally : Tally shifts p d

def Reveal.cost (a : Reveal) := packet a.m a.k a.v (finish a.v a.i a.p a.d)*8
def Reveal.pair (a : Reveal) := (a.v,a.i)

lemma Reveal.bound (a : Reveal) : a.cost ≤ bits (a.v.choose a.i)+81 := by
  have h := terminated a.small a.trace a.tally
  exact (inner_budget ..).trans (by omega)

theorem sum_packets (L : List Reveal) :
    (L.map Reveal.cost).sum ≤ bits ((L.map Reveal.v).sum.choose (L.map Reveal.i).sum) +
      82*L.length := by
  have h : (L.map Reveal.cost).sum ≤
      (L.map (fun a => bits (a.v.choose a.i))).sum+81*L.length := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have := a.bound
      simp only [List.length_cons, List.map_cons,List.sum_cons]
      omega
  have ht : ∀ p ∈ L.map Reveal.pair,p.2 ≤ p.1 := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact a.legal
  simpa [Function.comp_def,Reveal.pair] using
    (rolling_wire L.length _ (L.map Reveal.cost).sum ht (by simp)
      (by simpa [Function.comp_def,Reveal.pair] using h))

/-- The residual rows may always be appended with one fixed legal choice. -/
theorem sum_with_remainder (L : List Reveal) (n k : ℕ)
    (hn : (L.map Reveal.v).sum ≤ n) (hk : (L.map Reveal.i).sum ≤ k)
    (hr : k - (L.map Reveal.i).sum ≤ n - (L.map Reveal.v).sum) :
    (L.map Reveal.cost).sum ≤ bits (n.choose k) + 82*L.length := by
  apply (sum_packets L).trans
  apply Nat.add_le_add_right
  apply bits_mono
  have h := choose_separate (L.map Reveal.v).sum (n-(L.map Reveal.v).sum)
    (L.map Reveal.i).sum (k-(L.map Reveal.i).sum)
  rw [Nat.add_sub_of_le hn, Nat.add_sub_of_le hk] at h
  exact (Nat.le_mul_of_pos_right _ (Nat.choose_pos hr)).trans h

end Arith
end E84
